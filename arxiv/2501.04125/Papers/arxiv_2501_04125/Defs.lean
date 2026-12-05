module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein, "$G$-systems and 4E Cognitive Science", arXiv:2501.04125 (2025-01-07, v1),
https://arxiv.org/abs/2501.04125. Original paper copyright (c) 2025 Vadim K. Weinstein, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
constructions, and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Set.Function

/-!
# Core Definitions for $G$-Systems, Coupling, Dependence, and Causality

This module formalizes the foundational definitions of Vadim K. Weinstein,
*$G$-systems and 4E Cognitive Science* (`arXiv:2501.04125`,
`Coupling.tex`, Sections 1.3, 2, 2.2, 2.4, and 3):

1. **Core $G$-systems**: `GSystem`, extensionality (`GSystem.ext_apply`), discrete-time
   iteration (`GSystem.iterate`), state-index transport along bijections (`GSystem.reindex`),
   and pointwise algebraic structures (`Mul`, `Add`, `One`, `Zero`, `Semigroup`, `AddSemigroup`,
   `CommSemigroup`, `AddCommSemigroup`, `Monoid`, `AddMonoid`, `CommMonoid`, `AddCommMonoid`).
2. **Classical agent-environment model**: `ClassicalEnv`, `ClassicalAgent`, and
   `classicalCoupledStep` (Section 1.3).
3. **Restriction, zero-extension, and translation helpers**: `restrictSubset`, `restrictLeft`,
   `restrictRight`, `restrictInterLeft`, `restrictInterRight`, `restrictSet`, `extendZero`,
   `extendZeroUniv`, `translate`, and `translateUniv`, with `_def` and `@[simp]` evaluation APIs.
4. **Coupling**: `coupleSet` / `addCoupleSet` on $X \cup Y$ and `coupleCover` / `addCoupleCover`
   for a cover $X \cup Y = \mathrm{univ}$, with explicit branch evaluation lemmas on
   $X \setminus Y$, $X \cap Y$, and $Y \setminus X$.
5. **Closure, invariant subsets, and subsystems**: `IsClosedUnder`, `IsClosedUnder₂`,
   `coupleSetMem`, `coupleCoverMem`, `SubGSystem`, and `SubGSystem.ofClosed`.
6. **Gluing / pushout coupling**: `GluingRel`, `GluingPushout` ($X \cup_\zeta Y$),
   `GluingPushout.inl`, `GluingPushout.inr`, `GluingPushout.glue`, `GluingPushout.lift`,
   and `GSystem.coupleGlue` / `GSystem.addCoupleGlue` (Box 2).
7. **Reducibility and emergence**: `GSystem.IsReducible` / `GSystem.IsAddReducible` and
   `GSystem.IsEmergent` / `GSystem.IsAddEmergent` (Section 2.2).
8. **Dependence**: `GSystem.ModelsDepOn` and `GSystem.ModelsDep` (Section 2.4).
9. **Substitution and causality**: `GSystem.subst`, `GSystem.CausallyInfluencesOn`, and
   `GSystem.CausallyInfluences` (Section 3).

## Main declarations

* `Papers.arxiv_2501_04125.GSystem`, `Papers.arxiv_2501_04125.GSystem.ext_apply`,
  `Papers.arxiv_2501_04125.GSystem.iterate`, `Papers.arxiv_2501_04125.GSystem.reindex`,
  `Papers.arxiv_2501_04125.GSystem.instMul`, `Papers.arxiv_2501_04125.GSystem.instAdd`.
* `Papers.arxiv_2501_04125.ClassicalEnv`, `Papers.arxiv_2501_04125.ClassicalAgent`,
  `Papers.arxiv_2501_04125.classicalCoupledStep`.
* `Papers.arxiv_2501_04125.restrictSubset`, `Papers.arxiv_2501_04125.restrictLeft`,
  `Papers.arxiv_2501_04125.restrictRight`, `Papers.arxiv_2501_04125.restrictInterLeft`,
  `Papers.arxiv_2501_04125.restrictInterRight`, `Papers.arxiv_2501_04125.restrictSet`,
  `Papers.arxiv_2501_04125.extendZero`, `Papers.arxiv_2501_04125.extendZeroUniv`,
  `Papers.arxiv_2501_04125.translate`, `Papers.arxiv_2501_04125.translateUniv`.
* `Papers.arxiv_2501_04125.coupleSet`, `Papers.arxiv_2501_04125.addCoupleSet`,
  `Papers.arxiv_2501_04125.coupleCover`, `Papers.arxiv_2501_04125.addCoupleCover`.
* `Papers.arxiv_2501_04125.IsClosedUnder`, `Papers.arxiv_2501_04125.IsClosedUnder₂`,
  `Papers.arxiv_2501_04125.coupleSetMem`, `Papers.arxiv_2501_04125.coupleCoverMem`,
  `Papers.arxiv_2501_04125.SubGSystem`, `Papers.arxiv_2501_04125.SubGSystem.ofClosed`.
* `Papers.arxiv_2501_04125.GluingRel`, `Papers.arxiv_2501_04125.GluingPushout`,
  `Papers.arxiv_2501_04125.GluingPushout.inl`, `Papers.arxiv_2501_04125.GluingPushout.inr`,
  `Papers.arxiv_2501_04125.GluingPushout.glue`, `Papers.arxiv_2501_04125.GluingPushout.lift`,
  `Papers.arxiv_2501_04125.GSystem.coupleGlue`, `Papers.arxiv_2501_04125.GSystem.addCoupleGlue`.
* `Papers.arxiv_2501_04125.GSystem.IsReducible`, `Papers.arxiv_2501_04125.GSystem.IsAddReducible`,
  `Papers.arxiv_2501_04125.GSystem.IsEmergent`, `Papers.arxiv_2501_04125.GSystem.IsAddEmergent`.
* `Papers.arxiv_2501_04125.GSystem.ModelsDepOn`, `Papers.arxiv_2501_04125.GSystem.ModelsDep`.
* `Papers.arxiv_2501_04125.GSystem.subst`, `Papers.arxiv_2501_04125.GSystem.CausallyInfluencesOn`,
  `Papers.arxiv_2501_04125.GSystem.CausallyInfluences`.

## Source correspondence

* `Coupling.tex` (`arXiv:2501.04125v1`):
  - Section 1.3 (The classical model, lines 263–290):
    `ClassicalEnv`, `ClassicalAgent`, `classicalCoupledStep`.
  - Section 2 (lines 399–518):
    `GSystem`, `coupleSet`, `addCoupleSet`, `coupleCover`, `addCoupleCover`,
    `IsClosedUnder`, `IsClosedUnder₂`, `extendZero`, `extendZeroUniv`, `translate`,
    `translateUniv`, `coupleSetMem`, `coupleCoverMem`, `SubGSystem`, `SubGSystem.ofClosed`.
  - Section 2, Box 2 (lines 519–537):
    `GluingRel`, `GluingPushout`, `GluingPushout.inl`, `GluingPushout.inr`,
    `GluingPushout.glue`, `GluingPushout.lift`, `GSystem.coupleGlue`, `GSystem.addCoupleGlue`.
  - Section 2.2 (lines 568–579):
    `GSystem.IsReducible`, `GSystem.IsAddReducible`, `GSystem.IsEmergent`,
    `GSystem.IsAddEmergent`.
  - Section 2.4 (Dependence, lines 640–668):
    `GSystem.ModelsDepOn`, `GSystem.ModelsDep`.
  - Section 3 (Intervention and causality, lines 748–766):
    `GSystem.subst`, `GSystem.CausallyInfluencesOn`, `GSystem.CausallyInfluences`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04125

/-! ### 1. Core $G$-Systems -/

/-- A discrete-time `$G$-dynamical system` (`$G$-system`) over state value type `G` and index
type `X`, specified by a transition function `step : (X → G) → (X → G)`. -/
@[ext]
structure GSystem (G X : Type*) where
  /-- Transition function `G^X → G^X` of the `$G$-system`. -/
  step : (X → G) → (X → G)

namespace GSystem

section Core

variable {G X Y Z : Type*}

/-- Pointwise extensionality for `GSystem`s. -/
theorem ext_apply {α β : GSystem G X} (h : ∀ g x, α.step g x = β.step g x) : α = β :=
  GSystem.ext (funext fun g ↦ funext (h g))

/-- `n`-step iterate of a `$G$-system`, with transition function `sys.step^[n]`. -/
def iterate (sys : GSystem G X) (n : ℕ) : GSystem G X where
  step := sys.step^[n]

/-- Definitional unfolding of `GSystem.iterate`. -/
theorem iterate_def (sys : GSystem G X) (n : ℕ) :
    sys.iterate n = ⟨sys.step^[n]⟩ :=
  rfl

@[simp]
theorem iterate_step (sys : GSystem G X) (n : ℕ) :
    (sys.iterate n).step = sys.step^[n] :=
  rfl

/-- Zero-step iteration has the identity transition function. -/
theorem iterate_zero_step (sys : GSystem G X) :
    (sys.iterate 0).step = id :=
  rfl

@[simp]
theorem iterate_one (sys : GSystem G X) :
    sys.iterate 1 = sys :=
  rfl

/-- Successor iteration unfolds to composition on the left. -/
theorem iterate_succ (sys : GSystem G X) (n : ℕ) :
    (sys.iterate (n + 1)).step = sys.step ∘ (sys.iterate n).step :=
  Function.iterate_succ' sys.step n

/-- Successor iteration unfolds to composition on the right. -/
theorem iterate_succ' (sys : GSystem G X) (n : ℕ) :
    (sys.iterate (n + 1)).step = (sys.iterate n).step ∘ sys.step :=
  Function.iterate_succ sys.step n

/-- Iteration adds over step counts. -/
theorem iterate_add (sys : GSystem G X) (m n : ℕ) :
    (sys.iterate (m + n)).step = (sys.iterate m).step ∘ (sys.iterate n).step :=
  Function.iterate_add sys.step m n

/-- Transport a `$G$-system` along an equivalence `e : X ≃ Y` of index sets. -/
def reindex (sys : GSystem G X) (e : X ≃ Y) : GSystem G Y where
  step g y := sys.step (g ∘ e) (e.symm y)

/-- Definitional unfolding of `GSystem.reindex`. -/
theorem reindex_def (sys : GSystem G X) (e : X ≃ Y) :
    sys.reindex e = ⟨fun g y ↦ sys.step (g ∘ e) (e.symm y)⟩ :=
  rfl

/-- Unapplied transition function of a reindexed `$G$-system`. -/
theorem reindex_step (sys : GSystem G X) (e : X ≃ Y) (g : Y → G) :
    (sys.reindex e).step g = fun y ↦ sys.step (g ∘ e) (e.symm y) :=
  rfl

@[simp]
theorem reindex_step_apply (sys : GSystem G X) (e : X ≃ Y) (g : Y → G) (y : Y) :
    (sys.reindex e).step g y = sys.step (g ∘ e) (e.symm y) :=
  rfl

@[simp]
theorem reindex_refl (sys : GSystem G X) :
    sys.reindex (Equiv.refl X) = sys :=
  rfl

@[simp]
theorem reindex_trans (sys : GSystem G X) (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    (sys.reindex e₁).reindex e₂ = sys.reindex (e₁.trans e₂) :=
  rfl

/-- Reindexing by `e` and then `e.symm` recovers the original `$G$-system`. -/
theorem reindex_symm_reindex (sys : GSystem G X) (e : X ≃ Y) :
    (sys.reindex e).reindex e.symm = sys := by
  simp

private theorem reindex_step_iterate (sys : GSystem G X) (e : X ≃ Y) (n : ℕ) (g : Y → G) :
    ((sys.reindex e).step^[n]) g = fun y ↦ (sys.step^[n]) (g ∘ e) (e.symm y) := by
  induction n generalizing g with
  | zero =>
      funext y
      simp
  | succ n ih =>
      funext y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [reindex_step]
      have hcomp : (fun y ↦ (sys.step^[n]) (g ∘ e) (e.symm y)) ∘ e = (sys.step^[n]) (g ∘ e) := by
        funext x
        simp
      rw [ih g, hcomp]

/-- Reindexing commutes with iteration of `$G$-systems`. -/
theorem reindex_iterate (sys : GSystem G X) (e : X ≃ Y) (n : ℕ) :
    (sys.reindex e).iterate n = (sys.iterate n).reindex e := by
  ext g y
  exact congrFun (reindex_step_iterate sys e n g) y

end Core

section Algebraic

variable {G X Y : Type*}

/-- Pointwise multiplication of `$G$-systems` over a multiplicative magma `G`. -/
@[to_additive /-- Pointwise addition of `$G$-systems` over an additive magma `G`. -/]
instance instMul [Mul G] : Mul (GSystem G X) where
  mul α β := ⟨α.step * β.step⟩

/-- Definitional unfolding of pointwise multiplication of `$G$-systems`. -/
@[to_additive /-- Definitional unfolding of pointwise addition of `$G$-systems`. -/]
theorem mul_def [Mul G] (α β : GSystem G X) :
    α * β = ⟨α.step * β.step⟩ :=
  rfl

/-- Unapplied transition function of a pointwise product of `$G$-systems`. -/
@[to_additive /-- Unapplied transition function of a pointwise sum of `$G$-systems`. -/]
theorem mul_step [Mul G] (α β : GSystem G X) :
    (α * β).step = α.step * β.step :=
  rfl

@[to_additive (attr := simp)]
theorem mul_step_apply [Mul G] (α β : GSystem G X) (g : X → G) (x : X) :
    (α * β).step g x = α.step g x * β.step g x :=
  rfl

/-- Constant-one `$G$-system` over a pointed type `G`. -/
@[to_additive /-- Constant-zero `$G$-system` over a zero-pointed type `G`. -/]
instance instOne [One G] : One (GSystem G X) where
  one := ⟨1⟩

@[to_additive (attr := simp)]
theorem one_step_apply [One G] (g : X → G) (x : X) :
    (1 : GSystem G X).step g x = 1 :=
  rfl

/-- Pointwise semigroup structure on `GSystem G X` when `G` is a semigroup. -/
@[to_additive /-- Pointwise additive semigroup structure on `GSystem G X` when `G` is an additive
semigroup. -/]
instance instSemigroup [Semigroup G] : Semigroup (GSystem G X) where
  mul_assoc α β γ := by
    ext g x
    exact mul_assoc (α.step g x) (β.step g x) (γ.step g x)

/-- Pointwise commutative semigroup structure on `GSystem G X` when `G` is a commutative
semigroup. -/
@[to_additive /-- Pointwise additive commutative semigroup structure on `GSystem G X` when `G` is
an additive commutative semigroup. -/]
instance instCommSemigroup [CommSemigroup G] : CommSemigroup (GSystem G X) where
  mul_comm α β := by
    ext g x
    exact mul_comm (α.step g x) (β.step g x)

/-- Pointwise monoid structure on `GSystem G X` when `G` is a monoid. -/
@[to_additive /-- Pointwise additive monoid structure on `GSystem G X` when `G` is an additive
monoid. -/]
instance instMonoid [Monoid G] : Monoid (GSystem G X) where
  one_mul α := by
    ext g x
    exact one_mul (α.step g x)
  mul_one α := by
    ext g x
    exact mul_one (α.step g x)

/-- Pointwise commutative monoid structure on `GSystem G X` when `G` is a commutative monoid. -/
@[to_additive /-- Pointwise additive commutative monoid structure on `GSystem G X` when `G` is an
additive commutative monoid. -/]
instance instCommMonoid [CommMonoid G] : CommMonoid (GSystem G X) where
  mul_comm α β := mul_comm α β

/-- Reindexing distributes over pointwise multiplication of `$G$-systems`. -/
@[to_additive (attr := simp)
/-- Reindexing distributes over pointwise addition of `$G$-systems`. -/]
theorem reindex_mul [Mul G] (α β : GSystem G X) (e : X ≃ Y) :
    (α * β).reindex e = α.reindex e * β.reindex e :=
  rfl

end Algebraic

end GSystem

/-! ### 2. Classical Agent-Environment Model -/

section ClassicalModel

/-- External state space `(X, U, Y, h, f)` of the classical agent-environment model, consisting of
a configuration space `X`, motor command space `U`, sensor reading space `Y`, transition function
`transition : X → U → X`, and sensor map `sensor : X → Y`. -/
@[ext]
structure ClassicalEnv (X U Y : Type*) where
  /-- External configuration transition function `f : X × U → X`. -/
  transition : X → U → X
  /-- Sensor mapping `h : X → Y`. -/
  sensor : X → Y

/-- Internal state space `(I, φ, U, Y, π)` of the classical agent-environment model, consisting of
an internal state space `I`, motor command space `U`, sensor reading space `Y`, internal update
`internal : I → Y → I`, and policy `policy : I → U`. -/
@[ext]
structure ClassicalAgent (I U Y : Type*) where
  /-- Internal state transition function `φ : I × Y → I`. -/
  internal : I → Y → I
  /-- Agent motor policy `π : I → U`. -/
  policy : I → U

/-- Coupled transition step `I × X → I × X` of a classical environment `env` and agent `ag`:
from `(ι, x)`, compute `x' := env.transition x (ag.policy ι)` and update the internal state to
`ag.internal ι (env.sensor x')`. -/
def classicalCoupledStep {X I U Y : Type*} (env : ClassicalEnv X U Y)
    (ag : ClassicalAgent I U Y) : I × X → I × X
  | (ι, x) =>
      let x' := env.transition x (ag.policy ι)
      (ag.internal ι (env.sensor x'), x')

/-- Definitional unfolding of `classicalCoupledStep`. -/
theorem classicalCoupledStep_def {X I U Y : Type*} (env : ClassicalEnv X U Y)
    (ag : ClassicalAgent I U Y) (ι : I) (x : X) :
    classicalCoupledStep env ag (ι, x) =
      let x' := env.transition x (ag.policy ι)
      (ag.internal ι (env.sensor x'), x') :=
  rfl

@[simp]
theorem classicalCoupledStep_apply {X I U Y : Type*} (env : ClassicalEnv X U Y)
    (ag : ClassicalAgent I U Y) (ι : I) (x : X) :
    classicalCoupledStep env ag (ι, x) =
      (ag.internal ι (env.sensor (env.transition x (ag.policy ι))),
        env.transition x (ag.policy ι)) :=
  rfl

@[simp]
theorem classicalCoupledStep_fst {X I U Y : Type*} (env : ClassicalEnv X U Y)
    (ag : ClassicalAgent I U Y) (p : I × X) :
    (classicalCoupledStep env ag p).1 =
      ag.internal p.1 (env.sensor (env.transition p.2 (ag.policy p.1))) :=
  rfl

@[simp]
theorem classicalCoupledStep_snd {X I U Y : Type*} (env : ClassicalEnv X U Y)
    (ag : ClassicalAgent I U Y) (p : I × X) :
    (classicalCoupledStep env ag p).2 = env.transition p.2 (ag.policy p.1) :=
  rfl

end ClassicalModel

/-! ### 3. Restriction, Zero-Extension, and Translation Helpers -/

section RestrictionExtension

variable {Z G : Type*}

/-- Restrict a function `B → G` to a subset `A ⊆ B`. -/
def restrictSubset {A B : Set Z} (h : A ⊆ B) (g : B → G) : A → G :=
  fun a ↦ g ⟨a.1, h a.2⟩

/-- Definitional unfolding of `restrictSubset`. -/
theorem restrictSubset_def {A B : Set Z} (h : A ⊆ B) (g : B → G) :
    restrictSubset h g = fun a ↦ g ⟨a.1, h a.2⟩ :=
  rfl

@[simp]
theorem restrictSubset_apply {A B : Set Z} (h : A ⊆ B) (g : B → G) (a : A) :
    restrictSubset h g a = g ⟨a.1, h a.2⟩ :=
  rfl

@[simp]
theorem restrictSubset_self {A : Set Z} (h : A ⊆ A) (g : A → G) :
    restrictSubset h g = g :=
  rfl

/-- Transitivity of `restrictSubset`. -/
theorem restrictSubset_restrictSubset {A B C : Set Z} (hAB : A ⊆ B) (hBC : B ⊆ C) (g : C → G) :
    restrictSubset hAB (restrictSubset hBC g) = restrictSubset (hAB.trans hBC) g :=
  rfl

/-- `restrictSubset` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictSubset` preserves pointwise addition. -/]
theorem restrictSubset_mul [Mul G] {A B : Set Z} (h : A ⊆ B) (g₁ g₂ : B → G) :
    restrictSubset h (g₁ * g₂) = restrictSubset h g₁ * restrictSubset h g₂ :=
  rfl

/-- Restrict a function on `↥(X ∪ Y)` to `X`. -/
def restrictLeft (X Y : Set Z) (g : ↥(X ∪ Y) → G) : X → G :=
  restrictSubset Set.subset_union_left g

/-- Definitional unfolding of `restrictLeft`. -/
theorem restrictLeft_def (X Y : Set Z) (g : ↥(X ∪ Y) → G) :
    restrictLeft X Y g = fun x ↦ g ⟨x.1, Set.subset_union_left x.2⟩ :=
  rfl

@[simp]
theorem restrictLeft_apply (X Y : Set Z) (g : ↥(X ∪ Y) → G) (x : X) :
    restrictLeft X Y g x = g ⟨x.1, Set.subset_union_left x.2⟩ :=
  rfl

/-- `restrictLeft` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictLeft` preserves pointwise addition. -/]
theorem restrictLeft_mul [Mul G] (X Y : Set Z) (g₁ g₂ : ↥(X ∪ Y) → G) :
    restrictLeft X Y (g₁ * g₂) = restrictLeft X Y g₁ * restrictLeft X Y g₂ :=
  rfl

/-- Restrict a function on `↥(X ∪ Y)` to `Y`. -/
def restrictRight (X Y : Set Z) (g : ↥(X ∪ Y) → G) : Y → G :=
  restrictSubset Set.subset_union_right g

/-- Definitional unfolding of `restrictRight`. -/
theorem restrictRight_def (X Y : Set Z) (g : ↥(X ∪ Y) → G) :
    restrictRight X Y g = fun y ↦ g ⟨y.1, Set.subset_union_right y.2⟩ :=
  rfl

@[simp]
theorem restrictRight_apply (X Y : Set Z) (g : ↥(X ∪ Y) → G) (y : Y) :
    restrictRight X Y g y = g ⟨y.1, Set.subset_union_right y.2⟩ :=
  rfl

/-- `restrictRight` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictRight` preserves pointwise addition. -/]
theorem restrictRight_mul [Mul G] (X Y : Set Z) (g₁ g₂ : ↥(X ∪ Y) → G) :
    restrictRight X Y (g₁ * g₂) = restrictRight X Y g₁ * restrictRight X Y g₂ :=
  rfl

/-- Restrict a function on `X` to `X ∩ Y`. -/
def restrictInterLeft (X Y : Set Z) (g : X → G) : ↥(X ∩ Y) → G :=
  restrictSubset Set.inter_subset_left g

/-- Definitional unfolding of `restrictInterLeft`. -/
theorem restrictInterLeft_def (X Y : Set Z) (g : X → G) :
    restrictInterLeft X Y g = fun z ↦ g ⟨z.1, z.2.1⟩ :=
  rfl

@[simp]
theorem restrictInterLeft_apply (X Y : Set Z) (g : X → G) (z : ↥(X ∩ Y)) :
    restrictInterLeft X Y g z = g ⟨z.1, z.2.1⟩ :=
  rfl

/-- `restrictInterLeft` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictInterLeft` preserves pointwise addition. -/]
theorem restrictInterLeft_mul [Mul G] (X Y : Set Z) (g₁ g₂ : X → G) :
    restrictInterLeft X Y (g₁ * g₂) = restrictInterLeft X Y g₁ * restrictInterLeft X Y g₂ :=
  rfl

/-- Restrict a function on `Y` to `X ∩ Y`. -/
def restrictInterRight (X Y : Set Z) (g : Y → G) : ↥(X ∩ Y) → G :=
  restrictSubset Set.inter_subset_right g

/-- Definitional unfolding of `restrictInterRight`. -/
theorem restrictInterRight_def (X Y : Set Z) (g : Y → G) :
    restrictInterRight X Y g = fun z ↦ g ⟨z.1, z.2.2⟩ :=
  rfl

@[simp]
theorem restrictInterRight_apply (X Y : Set Z) (g : Y → G) (z : ↥(X ∩ Y)) :
    restrictInterRight X Y g z = g ⟨z.1, z.2.2⟩ :=
  rfl

/-- `restrictInterRight` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictInterRight` preserves pointwise addition. -/]
theorem restrictInterRight_mul [Mul G] (X Y : Set Z) (g₁ g₂ : Y → G) :
    restrictInterRight X Y (g₁ * g₂) = restrictInterRight X Y g₁ * restrictInterRight X Y g₂ :=
  rfl

/-- Restrict a global state function `Z → G` to a subset `S : Set Z`. -/
def restrictSet (S : Set Z) (g : Z → G) : S → G :=
  fun s ↦ g s.1

/-- Definitional unfolding of `restrictSet`. -/
theorem restrictSet_def (S : Set Z) (g : Z → G) :
    restrictSet S g = fun s ↦ g s.1 :=
  rfl

@[simp]
theorem restrictSet_apply (S : Set Z) (g : Z → G) (s : S) :
    restrictSet S g s = g s.1 :=
  rfl

/-- `restrictSet` preserves pointwise multiplication. -/
@[to_additive (attr := simp) /-- `restrictSet` preserves pointwise addition. -/]
theorem restrictSet_mul [Mul G] (S : Set Z) (g₁ g₂ : Z → G) :
    restrictSet S (g₁ * g₂) = restrictSet S g₁ * restrictSet S g₂ :=
  rfl

/-- Restricting `restrictSet B g` along `h : A ⊆ B` yields `restrictSet A g`. -/
@[simp]
theorem restrictSubset_restrictSet {A B : Set Z} (h : A ⊆ B) (g : Z → G) :
    restrictSubset h (restrictSet B g) = restrictSet A g :=
  rfl

@[simp]
theorem restrictLeft_restrictSet (X Y : Set Z) (g : Z → G) :
    restrictLeft X Y (restrictSet (X ∪ Y) g) = restrictSet X g :=
  rfl

@[simp]
theorem restrictRight_restrictSet (X Y : Set Z) (g : Z → G) :
    restrictRight X Y (restrictSet (X ∪ Y) g) = restrictSet Y g :=
  rfl

@[simp]
theorem restrictInterLeft_restrictSet (X Y : Set Z) (g : Z → G) :
    restrictInterLeft X Y (restrictSet X g) = restrictSet (X ∩ Y) g :=
  rfl

@[simp]
theorem restrictInterRight_restrictSet (X Y : Set Z) (g : Z → G) :
    restrictInterRight X Y (restrictSet Y g) = restrictSet (X ∩ Y) g :=
  rfl

/-- Restricting a function on `X ∪ Y` to `X` and then `X ∩ Y` equals restricting to `Y` and then
`X ∩ Y`. -/
theorem restrictInterLeft_restrictLeft (X Y : Set Z) (g : ↥(X ∪ Y) → G) :
    restrictInterLeft X Y (restrictLeft X Y g) = restrictInterRight X Y (restrictRight X Y g) :=
  rfl

/-- Agreement on a set `S` is equivalent to equality of restrictions via `restrictSet S`. -/
theorem eqOn_iff_restrictSet_eq (S : Set Z) (g₀ g₁ : Z → G) :
    S.EqOn g₀ g₁ ↔ restrictSet S g₀ = restrictSet S g₁ := by
  constructor
  · intro h
    funext s
    exact h s.2
  · intro h x hx
    exact congrFun h ⟨x, hx⟩

/-- Extend a partial function `g : A → G` to a target subset `B : Set Z` by `0` outside `A`. -/
noncomputable def extendZero [Zero G] {A : Set Z} (B : Set Z) (g : A → G) : B → G := by
  classical
  exact fun b ↦ if hb : b.1 ∈ A then g ⟨b.1, hb⟩ else 0

/-- Definitional unfolding of `extendZero`. -/
theorem extendZero_def [Zero G] {A : Set Z} (B : Set Z) (g : A → G) :
    extendZero B g = by
      classical
      exact fun b ↦ if hb : b.1 ∈ A then g ⟨b.1, hb⟩ else 0 :=
  rfl

@[simp]
theorem extendZero_of_mem [Zero G] {A : Set Z} (B : Set Z) (g : A → G)
    {b : B} (hb : b.1 ∈ A) :
    extendZero B g b = g ⟨b.1, hb⟩ := by
  classical
  change (if h : b.1 ∈ A then g ⟨b.1, h⟩ else 0) = g ⟨b.1, hb⟩
  exact dite_eq_left_of_eq_true (eq_true hb)

@[simp]
theorem extendZero_of_notMem [Zero G] {A : Set Z} (B : Set Z) (g : A → G)
    {b : B} (hb : b.1 ∉ A) :
    extendZero B g b = 0 := by
  classical
  change (if h : b.1 ∈ A then g ⟨b.1, h⟩ else 0) = 0
  exact dite_eq_right_of_eq_false (eq_false hb)

@[simp]
theorem extendZero_zero [Zero G] (A B : Set Z) :
    extendZero B (0 : A → G) = 0 := by
  funext b
  classical
  by_cases hb : b.1 ∈ A <;> simp [hb]

@[simp]
theorem extendZero_add [AddZeroClass G] {A : Set Z} (B : Set Z) (g₁ g₂ : A → G) :
    extendZero B (g₁ + g₂) = extendZero B g₁ + extendZero B g₂ := by
  funext b
  classical
  by_cases hb : b.1 ∈ A <;> simp [hb]

@[simp]
theorem extendZero_neg [SubNegZeroMonoid G] {A : Set Z} (B : Set Z) (g : A → G) :
    extendZero B (-g) = -extendZero B g := by
  funext b
  classical
  by_cases hb : b.1 ∈ A <;> simp [hb]

@[simp]
theorem restrictSubset_extendZero [Zero G] {A B : Set Z} (h : A ⊆ B) (g : A → G) :
    restrictSubset h (extendZero B g) = g := by
  funext a
  dsimp only [restrictSubset_apply]
  exact extendZero_of_mem B g a.2

@[simp]
theorem restrictLeft_extendZero_left [Zero G] (X Y : Set Z) (g : X → G) :
    restrictLeft X Y (extendZero (X ∪ Y) g) = g :=
  restrictSubset_extendZero Set.subset_union_left g

@[simp]
theorem restrictRight_extendZero_right [Zero G] (X Y : Set Z) (g : Y → G) :
    restrictRight X Y (extendZero (X ∪ Y) g) = g :=
  restrictSubset_extendZero Set.subset_union_right g

/-- Restricting the zero-extension from `Y` to `X ∪ Y` back to `X` agrees with `extendZero X`. -/
theorem restrictLeft_extendZero_right [Zero G] (X Y : Set Z) (g : Y → G) :
    restrictLeft X Y (extendZero (X ∪ Y) g) = extendZero X g := by
  funext x
  classical
  by_cases hy : x.1 ∈ Y <;> simp [hy]

/-- Restricting the zero-extension from `X` to `X ∪ Y` back to `Y` agrees with `extendZero Y`. -/
theorem restrictRight_extendZero_left [Zero G] (X Y : Set Z) (g : X → G) :
    restrictRight X Y (extendZero (X ∪ Y) g) = extendZero Y g := by
  funext y
  classical
  by_cases hx : y.1 ∈ X <;> simp [hx]

/-- Extending `restrictInterRight X Y g` to `X` by zero equals extending `g` to `X` by zero. -/
theorem extendZero_restrictInterRight [Zero G] (X Y : Set Z) (g : Y → G) :
    extendZero X (restrictInterRight X Y g) = extendZero X g := by
  funext x
  classical
  by_cases hy : x.1 ∈ Y
  · have hxy : x.1 ∈ X ∩ Y := ⟨x.2, hy⟩
    simp [hxy, hy]
  · have hxy : x.1 ∉ X ∩ Y := fun h ↦ hy h.2
    simp [hxy, hy]

/-- Extending `restrictInterLeft X Y g` to `Y` by zero equals extending `g` to `Y` by zero. -/
theorem extendZero_restrictInterLeft [Zero G] (X Y : Set Z) (g : X → G) :
    extendZero Y (restrictInterLeft X Y g) = extendZero Y g := by
  funext y
  classical
  by_cases hx : y.1 ∈ X
  · have hxy : y.1 ∈ X ∩ Y := ⟨hx, y.2⟩
    simp [hxy, hx]
  · have hxy : y.1 ∉ X ∩ Y := fun h ↦ hx h.1
    simp [hxy, hx]

/-- Extend a partial function `g : A → G` to the ambient space `Z → G` by `0` outside `A`. -/
noncomputable def extendZeroUniv [Zero G] {A : Set Z} (g : A → G) : Z → G := by
  classical
  exact fun z ↦ if hz : z ∈ A then g ⟨z, hz⟩ else 0

/-- Definitional unfolding of `extendZeroUniv`. -/
theorem extendZeroUniv_def [Zero G] {A : Set Z} (g : A → G) :
    extendZeroUniv g = by
      classical
      exact fun z ↦ if hz : z ∈ A then g ⟨z, hz⟩ else 0 :=
  rfl

@[simp]
theorem extendZeroUniv_of_mem [Zero G] {A : Set Z} (g : A → G) {z : Z} (hz : z ∈ A) :
    extendZeroUniv g z = g ⟨z, hz⟩ := by
  classical
  change (if h : z ∈ A then g ⟨z, h⟩ else 0) = g ⟨z, hz⟩
  exact dite_eq_left_of_eq_true (eq_true hz)

@[simp]
theorem extendZeroUniv_of_notMem [Zero G] {A : Set Z} (g : A → G) {z : Z} (hz : z ∉ A) :
    extendZeroUniv g z = 0 := by
  classical
  change (if h : z ∈ A then g ⟨z, h⟩ else 0) = 0
  exact dite_eq_right_of_eq_false (eq_false hz)

@[simp]
theorem restrictSet_extendZeroUniv [Zero G] (A : Set Z) (g : A → G) :
    restrictSet A (extendZeroUniv g) = g := by
  funext a
  exact extendZeroUniv_of_mem g a.2

/-- Restricting `extendZeroUniv g` to any subset `B` equals `extendZero B g`. -/
theorem restrictSet_extendZeroUniv_eq_extendZero [Zero G] {A : Set Z} (B : Set Z) (g : A → G) :
    restrictSet B (extendZeroUniv g) = extendZero B g := by
  funext b
  classical
  by_cases hb : b.1 ∈ A <;> simp [hb]

@[simp]
theorem extendZeroUniv_zero [Zero G] (A : Set Z) :
    extendZeroUniv (0 : A → G) = 0 := by
  funext z
  classical
  by_cases hz : z ∈ A <;> simp [hz]

@[simp]
theorem extendZeroUniv_add [AddZeroClass G] {A : Set Z} (g₁ g₂ : A → G) :
    extendZeroUniv (g₁ + g₂) = extendZeroUniv g₁ + extendZeroUniv g₂ := by
  funext z
  classical
  by_cases hz : z ∈ A <;> simp [hz]

@[simp]
theorem extendZeroUniv_neg [SubNegZeroMonoid G] {A : Set Z} (g : A → G) :
    extendZeroUniv (-g) = -extendZeroUniv g := by
  funext z
  classical
  by_cases hz : z ∈ A <;> simp [hz]

/-- Left translation action of `g : A → G` on `h : B → G` via zero-extension. -/
noncomputable def translate [Zero G] [Add G] {A B : Set Z} (g : A → G) (h : B → G) : B → G :=
  extendZero B g + h

/-- Definitional unfolding of `translate`. -/
theorem translate_def [Zero G] [Add G] {A B : Set Z} (g : A → G) (h : B → G) :
    translate g h = extendZero B g + h :=
  rfl

@[simp]
theorem translate_apply [Zero G] [Add G] {A B : Set Z} (g : A → G) (h : B → G) (b : B) :
    translate g h b = extendZero B g b + h b :=
  rfl

/-- Evaluation of `translate g h` at a point `b : B` belonging to `A`. -/
theorem translate_of_mem [Zero G] [Add G] {A B : Set Z} (g : A → G) (h : B → G)
    {b : B} (hb : b.1 ∈ A) :
    translate g h b = g ⟨b.1, hb⟩ + h b := by
  simp [hb]

/-- Evaluation of `translate g h` at a point `b : B` outside `A`. -/
theorem translate_of_notMem [AddZeroClass G] {A B : Set Z} (g : A → G) (h : B → G)
    {b : B} (hb : b.1 ∉ A) :
    translate g h b = h b := by
  simp [hb]

@[simp]
theorem translate_zero [AddZeroClass G] {A B : Set Z} (h : B → G) :
    translate (0 : A → G) h = h := by
  funext b
  simp

/-- Translation on `B → G` is associative with respect to addition on `A → G`. -/
theorem translate_add [AddMonoid G] {A B : Set Z} (g₁ g₂ : A → G) (h : B → G) :
    translate (g₁ + g₂) h = translate g₁ (translate g₂ h) := by
  funext b
  simp [add_assoc]

/-- Left translation action of `g : A → G` on `h : Z → G` via zero-extension. -/
noncomputable def translateUniv [Zero G] [Add G] {A : Set Z} (g : A → G) (h : Z → G) : Z → G :=
  extendZeroUniv g + h

/-- Definitional unfolding of `translateUniv`. -/
theorem translateUniv_def [Zero G] [Add G] {A : Set Z} (g : A → G) (h : Z → G) :
    translateUniv g h = extendZeroUniv g + h :=
  rfl

@[simp]
theorem translateUniv_apply [Zero G] [Add G] {A : Set Z} (g : A → G) (h : Z → G) (z : Z) :
    translateUniv g h z = extendZeroUniv g z + h z :=
  rfl

/-- Evaluation of `translateUniv g h` at a point `z ∈ A`. -/
theorem translateUniv_of_mem [Zero G] [Add G] {A : Set Z} (g : A → G) (h : Z → G)
    {z : Z} (hz : z ∈ A) :
    translateUniv g h z = g ⟨z, hz⟩ + h z := by
  simp [hz]

/-- Evaluation of `translateUniv g h` at a point `z ∉ A`. -/
theorem translateUniv_of_notMem [AddZeroClass G] {A : Set Z} (g : A → G) (h : Z → G)
    {z : Z} (hz : z ∉ A) :
    translateUniv g h z = h z := by
  simp [hz]

@[simp]
theorem translateUniv_zero [AddZeroClass G] {A : Set Z} (h : Z → G) :
    translateUniv (0 : A → G) h = h := by
  funext z
  simp

/-- Global translation is associative with respect to addition on `A → G`. -/
theorem translateUniv_add [AddMonoid G] {A : Set Z} (g₁ g₂ : A → G) (h : Z → G) :
    translateUniv (g₁ + g₂) h = translateUniv g₁ (translateUniv g₂ h) := by
  funext z
  simp [add_assoc]

/-- Restricting a global translation to `B` yields the subset translation on `B`. -/
theorem restrictSet_translateUniv [Zero G] [Add G] {A : Set Z} (B : Set Z)
    (g : A → G) (h : Z → G) :
    restrictSet B (translateUniv g h) = translate g (restrictSet B h) := by
  rw [translateUniv_def, translate_def, restrictSet_add, restrictSet_extendZeroUniv_eq_extendZero]

end RestrictionExtension

/-! ### 4. Coupling of $G$-Systems -/

section Coupling

variable {Z G : Type*}

/-- Coupling of two multiplicative `$G$-systems` `α : GSystem G X` and `β : GSystem G Y` on
`X ∪ Y`. -/
@[to_additive addCoupleSet
/-- Coupling of two additive `$G$-systems` `α : GSystem G X` and `β : GSystem G Y` on
`X ∪ Y`. -/]
noncomputable def coupleSet [Mul G] (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y) :
    GSystem G ↥(X ∪ Y) where
  step g z := by
    classical
    exact if hx : z.1 ∈ X then
      if hy : z.1 ∈ Y then
        α.step (restrictLeft X Y g) ⟨z.1, hx⟩ * β.step (restrictRight X Y g) ⟨z.1, hy⟩
      else
        α.step (restrictLeft X Y g) ⟨z.1, hx⟩
    else
      β.step (restrictRight X Y g) ⟨z.1, z.2.resolve_left hx⟩

/-- Definitional unfolding of `coupleSet`. -/
@[to_additive addCoupleSet_def /-- Definitional unfolding of `addCoupleSet`. -/]
theorem coupleSet_def [Mul G] (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y) :
    coupleSet X Y α β = ⟨fun g z ↦ by
      classical
      exact if hx : z.1 ∈ X then
        if hy : z.1 ∈ Y then
          α.step (restrictLeft X Y g) ⟨z.1, hx⟩ * β.step (restrictRight X Y g) ⟨z.1, hy⟩
        else
          α.step (restrictLeft X Y g) ⟨z.1, hx⟩
      else
        β.step (restrictRight X Y g) ⟨z.1, z.2.resolve_left hx⟩⟩ :=
  rfl

@[to_additive (attr := simp) addCoupleSet_apply_of_mem_sdiff]
theorem coupleSet_apply_of_mem_sdiff [Mul G] (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    (g : ↥(X ∪ Y) → G) {z : ↥(X ∪ Y)} (hz : z.1 ∈ X \ Y) :
    (coupleSet X Y α β).step g z = α.step (restrictLeft X Y g) ⟨z.1, hz.1⟩ := by
  rw [coupleSet_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hz.1), dite_eq_right_of_eq_false (eq_false hz.2)]

@[to_additive (attr := simp) addCoupleSet_apply_of_mem_inter]
theorem coupleSet_apply_of_mem_inter [Mul G] (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    (g : ↥(X ∪ Y) → G) {z : ↥(X ∪ Y)} (hz : z.1 ∈ X ∩ Y) :
    (coupleSet X Y α β).step g z =
      α.step (restrictLeft X Y g) ⟨z.1, hz.1⟩ * β.step (restrictRight X Y g) ⟨z.1, hz.2⟩ := by
  rw [coupleSet_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hz.1), dite_eq_left_of_eq_true (eq_true hz.2)]

@[to_additive (attr := simp) addCoupleSet_apply_of_mem_sdiff_right]
theorem coupleSet_apply_of_mem_sdiff_right [Mul G] (X Y : Set Z)
    (α : GSystem G X) (β : GSystem G Y) (g : ↥(X ∪ Y) → G) {z : ↥(X ∪ Y)} (hz : z.1 ∈ Y \ X) :
    (coupleSet X Y α β).step g z = β.step (restrictRight X Y g) ⟨z.1, hz.1⟩ := by
  rw [coupleSet_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hz.2)]

/-- Over an `AddZeroClass`, `addCoupleSet` is the sum of the zero-extensions of `α.step` and
`β.step` to `X ∪ Y`. -/
theorem addCoupleSet_step_eq_extendZero [AddZeroClass G] (X Y : Set Z)
    (α : GSystem G X) (β : GSystem G Y) (g : ↥(X ∪ Y) → G) :
    (addCoupleSet X Y α β).step g =
      extendZero (X ∪ Y) (α.step (restrictLeft X Y g)) +
        extendZero (X ∪ Y) (β.step (restrictRight X Y g)) := by
  funext z
  classical
  by_cases hx : z.1 ∈ X
  · by_cases hy : z.1 ∈ Y
    · have hz : z.1 ∈ X ∩ Y := ⟨hx, hy⟩
      simp [hz, hx, hy]
    · have hz : z.1 ∈ X \ Y := ⟨hx, hy⟩
      simp [hz, hx, hy]
  · have hy : z.1 ∈ Y := z.2.resolve_left hx
    have hz : z.1 ∈ Y \ X := ⟨hy, hx⟩
    simp [hz, hx, hy]

/-- Coupling of two multiplicative `$G$-systems` `α : GSystem G X` and `β : GSystem G Y` on `Z`
when `X ∪ Y = Set.univ`. -/
@[to_additive addCoupleCover
/-- Coupling of two additive `$G$-systems` `α : GSystem G X` and `β : GSystem G Y` on `Z`
when `X ∪ Y = Set.univ`. -/]
noncomputable def coupleCover [Mul G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) : GSystem G Z where
  step g z := by
    classical
    have hz : z ∈ X ∪ Y := by
      rw [hcov]
      exact Set.mem_univ z
    exact if hx : z ∈ X then
      if hy : z ∈ Y then
        α.step (restrictSet X g) ⟨z, hx⟩ * β.step (restrictSet Y g) ⟨z, hy⟩
      else
        α.step (restrictSet X g) ⟨z, hx⟩
    else
      β.step (restrictSet Y g) ⟨z, hz.resolve_left hx⟩

/-- Definitional unfolding of `coupleCover`. -/
@[to_additive addCoupleCover_def /-- Definitional unfolding of `addCoupleCover`. -/]
theorem coupleCover_def [Mul G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) :
    coupleCover X Y hcov α β = ⟨fun g z ↦ by
      classical
      have hz : z ∈ X ∪ Y := by
        rw [hcov]
        exact Set.mem_univ z
      exact if hx : z ∈ X then
        if hy : z ∈ Y then
          α.step (restrictSet X g) ⟨z, hx⟩ * β.step (restrictSet Y g) ⟨z, hy⟩
        else
          α.step (restrictSet X g) ⟨z, hx⟩
      else
        β.step (restrictSet Y g) ⟨z, hz.resolve_left hx⟩⟩ :=
  rfl

@[to_additive (attr := simp) addCoupleCover_apply_of_mem_sdiff]
theorem coupleCover_apply_of_mem_sdiff [Mul G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) (g : Z → G) {z : Z} (hz : z ∈ X \ Y) :
    (coupleCover X Y hcov α β).step g z = α.step (restrictSet X g) ⟨z, hz.1⟩ := by
  rw [coupleCover_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hz.1), dite_eq_right_of_eq_false (eq_false hz.2)]

@[to_additive (attr := simp) addCoupleCover_apply_of_mem_inter]
theorem coupleCover_apply_of_mem_inter [Mul G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) (g : Z → G) {z : Z} (hz : z ∈ X ∩ Y) :
    (coupleCover X Y hcov α β).step g z =
      α.step (restrictSet X g) ⟨z, hz.1⟩ * β.step (restrictSet Y g) ⟨z, hz.2⟩ := by
  rw [coupleCover_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hz.1), dite_eq_left_of_eq_true (eq_true hz.2)]

@[to_additive (attr := simp) addCoupleCover_apply_of_mem_sdiff_right]
theorem coupleCover_apply_of_mem_sdiff_right [Mul G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) (g : Z → G) {z : Z} (hz : z ∈ Y \ X) :
    (coupleCover X Y hcov α β).step g z = β.step (restrictSet Y g) ⟨z, hz.1⟩ := by
  rw [coupleCover_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hz.2)]

/-- Over an `AddZeroClass`, `addCoupleCover` is the sum of the global zero-extensions of
`α.step` and `β.step`. -/
theorem addCoupleCover_step_eq_extendZeroUniv [AddZeroClass G] (X Y : Set Z)
    (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y) (g : Z → G) :
    (addCoupleCover X Y hcov α β).step g =
      extendZeroUniv (α.step (restrictSet X g)) + extendZeroUniv (β.step (restrictSet Y g)) := by
  funext z
  classical
  have hmem : z ∈ X ∪ Y := by
    rw [hcov]
    exact Set.mem_univ z
  by_cases hx : z ∈ X
  · by_cases hy : z ∈ Y
    · have hz : z ∈ X ∩ Y := ⟨hx, hy⟩
      simp [hz, hx, hy]
    · have hz : z ∈ X \ Y := ⟨hx, hy⟩
      simp [hz, hx, hy]
  · have hy : z ∈ Y := hmem.resolve_left hx
    have hz : z ∈ Y \ X := ⟨hy, hx⟩
    simp [hz, hx, hy]

end Coupling

/-! ### 5. Closure, Coupled Subsets, and `SubGSystem` -/

section ClosureAndSubGSystem

/-- A subset `C : Set A` is closed under a unary map `f : A → A` if `f '' C ⊆ C`. -/
def IsClosedUnder {A : Type*} (f : A → A) (C : Set A) : Prop :=
  f '' C ⊆ C

/-- Definitional unfolding of `IsClosedUnder`. -/
theorem isClosedUnder_def {A : Type*} (f : A → A) (C : Set A) :
    IsClosedUnder f C = (f '' C ⊆ C) :=
  rfl

/-- Characterization of `IsClosedUnder` via `Set.MapsTo`. -/
theorem isClosedUnder_iff_mapsTo {A : Type*} (f : A → A) (C : Set A) :
    IsClosedUnder f C ↔ Set.MapsTo f C C :=
  Set.image_subset_iff

/-- Elementwise characterization of `IsClosedUnder`. -/
theorem isClosedUnder_iff_forall {A : Type*} (f : A → A) (C : Set A) :
    IsClosedUnder f C ↔ ∀ c ∈ C, f c ∈ C :=
  Set.image_subset_iff

/-- A subset `C : Set A` is closed under a binary map `f : A → D → A` if `f c d ∈ C` for all
`c ∈ C` and `d : D`. -/
def IsClosedUnder₂ {A D : Type*} (f : A → D → A) (C : Set A) : Prop :=
  ∀ c ∈ C, ∀ d : D, f c d ∈ C

/-- Definitional unfolding of `IsClosedUnder₂`. -/
theorem isClosedUnder₂_def {A D : Type*} (f : A → D → A) (C : Set A) :
    IsClosedUnder₂ f C = (∀ c ∈ C, ∀ d : D, f c d ∈ C) :=
  rfl

/-- Equivalence characterization of `IsClosedUnder₂`. -/
theorem isClosedUnder₂_iff {A D : Type*} (f : A → D → A) (C : Set A) :
    IsClosedUnder₂ f C ↔ ∀ c ∈ C, ∀ d : D, f c d ∈ C :=
  Iff.rfl

/-- Coupled state subset `H₀ * H₁ ⊆ (↥(X ∪ Y) → G)` consisting of states whose restrictions to `X`
and `Y` lie in `H₀` and `H₁` respectively. -/
def coupleSetMem {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G)) :
    Set (↥(X ∪ Y) → G) :=
  {h | restrictLeft X Y h ∈ H₀ ∧ restrictRight X Y h ∈ H₁}

/-- Definitional unfolding of `coupleSetMem`. -/
theorem coupleSetMem_def {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G)) :
    coupleSetMem X Y H₀ H₁ = {h | restrictLeft X Y h ∈ H₀ ∧ restrictRight X Y h ∈ H₁} :=
  rfl

@[simp]
theorem mem_coupleSetMem_iff {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G))
    (h : ↥(X ∪ Y) → G) :
    h ∈ coupleSetMem X Y H₀ H₁ ↔ restrictLeft X Y h ∈ H₀ ∧ restrictRight X Y h ∈ H₁ :=
  Iff.rfl

/-- Coupled state subset `H₀ * H₁ ⊆ (Z → G)` consisting of global states whose restrictions to
`X` and `Y` lie in `H₀` and `H₁` respectively. -/
def coupleCoverMem {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G)) :
    Set (Z → G) :=
  {h | restrictSet X h ∈ H₀ ∧ restrictSet Y h ∈ H₁}

/-- Definitional unfolding of `coupleCoverMem`. -/
theorem coupleCoverMem_def {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G)) :
    coupleCoverMem X Y H₀ H₁ = {h | restrictSet X h ∈ H₀ ∧ restrictSet Y h ∈ H₁} :=
  rfl

@[simp]
theorem mem_coupleCoverMem_iff {Z G : Type*} (X Y : Set Z) (H₀ : Set (X → G)) (H₁ : Set (Y → G))
    (h : Z → G) :
    h ∈ coupleCoverMem X Y H₀ H₁ ↔ restrictSet X h ∈ H₀ ∧ restrictSet Y h ∈ H₁ :=
  Iff.rfl

/-- A restricted `$G$-system` `(H, α)` consisting of a subset `carrier ⊆ (X → G)` and an
endo-transition map `step : carrier → carrier`. -/
structure SubGSystem (G X : Type*) where
  /-- Subset of admissible state functions `X → G`. -/
  carrier : Set (X → G)
  /-- Transition map restricted to `carrier`. -/
  step : carrier → carrier

namespace SubGSystem

variable {G X : Type*}

/-- Extensionality for `SubGSystem`: equal carriers and equal underlying transition values. -/
@[ext]
theorem ext {S₁ S₂ : SubGSystem G X} (hcarrier : S₁.carrier = S₂.carrier)
    (hstep : ∀ (g : X → G) (hg₁ : g ∈ S₁.carrier) (hg₂ : g ∈ S₂.carrier),
      (S₁.step ⟨g, hg₁⟩ : X → G) = (S₂.step ⟨g, hg₂⟩ : X → G)) :
    S₁ = S₂ := by
  cases S₁ with
  | mk c₁ s₁ =>
    cases S₂ with
    | mk c₂ s₂ =>
      simp only at hcarrier
      subst hcarrier
      congr 1
      funext ⟨g, hg⟩
      exact Subtype.ext (hstep g hg hg)

/-- Construct a `SubGSystem G X` by restricting a `$G$-system` `sys` to a closed subset `H`. -/
def ofClosed (sys : GSystem G X) {H : Set (X → G)} (hH : IsClosedUnder sys.step H) :
    SubGSystem G X where
  carrier := H
  step x := ⟨sys.step x.1, (isClosedUnder_iff_forall sys.step H).mp hH x.1 x.2⟩

/-- Definitional unfolding of `SubGSystem.ofClosed`. -/
theorem ofClosed_def (sys : GSystem G X) {H : Set (X → G)} (hH : IsClosedUnder sys.step H) :
    ofClosed sys hH =
      ⟨H, fun x ↦ ⟨sys.step x.1, (isClosedUnder_iff_forall sys.step H).mp hH x.1 x.2⟩⟩ :=
  rfl

@[simp]
theorem ofClosed_carrier (sys : GSystem G X) {H : Set (X → G)} (hH : IsClosedUnder sys.step H) :
    (ofClosed sys hH).carrier = H :=
  rfl

@[simp]
theorem coe_ofClosed_step (sys : GSystem G X) {H : Set (X → G)} (hH : IsClosedUnder sys.step H)
    (x : (ofClosed sys hH).carrier) :
    ((ofClosed sys hH).step x : X → G) = sys.step x.1 :=
  rfl

end SubGSystem

end ClosureAndSubGSystem

/-! ### 6. Gluing / Pushout Coupling (Box 2) -/

section GluingPushout

/-- Generating relation on `X ⊕ Y` identifying each `a : A` with `ζ a : B` along a gluing
bijection `ζ : A ≃ B`. -/
inductive GluingRel {X Y : Type*} (A : Set X) (B : Set Y) (ζ : A ≃ B) :
    X ⊕ Y → X ⊕ Y → Prop
  /-- Identify `Sum.inl a.1` with `Sum.inr (ζ a).1` for `a : A`. -/
  | glue (a : A) : GluingRel A B ζ (Sum.inl a.1) (Sum.inr (ζ a).1)

/-- Pushout `X ∪_ζ Y` of `X` and `Y` along a gluing bijection `ζ : A ≃ B`. -/
abbrev GluingPushout {X Y : Type*} (A : Set X) (B : Set Y) (ζ : A ≃ B) : Type _ :=
  Quot (GluingRel A B ζ)

namespace GluingPushout

variable {X Y : Type*} {A : Set X} {B : Set Y} {ζ : A ≃ B}

/-- Canonical inclusion of `X` into the pushout `GluingPushout A B ζ`. -/
def inl (x : X) : GluingPushout A B ζ :=
  Quot.mk (GluingRel A B ζ) (Sum.inl x)

/-- Canonical inclusion of `Y` into the pushout `GluingPushout A B ζ`. -/
def inr (y : Y) : GluingPushout A B ζ :=
  Quot.mk (GluingRel A B ζ) (Sum.inr y)

/-- Gluing equality identifying `inl a.1` with `inr (ζ a).1` in `GluingPushout A B ζ`. -/
theorem glue (a : A) :
    (inl a.1 : GluingPushout A B ζ) = inr (ζ a).1 :=
  Quot.sound (GluingRel.glue a)

/-- Universal property of `GluingPushout A B ζ`: descend compatible maps `f : X → Z` and
`g : Y → Z` satisfying `f a.1 = g (ζ a).1` for all `a : A`. -/
def lift {Z : Sort*} (f : X → Z) (g : Y → Z) (h : ∀ a : A, f a.1 = g (ζ a).1) :
    GluingPushout A B ζ → Z :=
  Quot.lift (fun s ↦ match s with | Sum.inl x => f x | Sum.inr y => g y) (by
    rintro _ _ ⟨a⟩
    exact h a)

/-- Definitional unfolding of `GluingPushout.lift`. -/
theorem lift_def {Z : Sort*} (f : X → Z) (g : Y → Z) (h : ∀ a : A, f a.1 = g (ζ a).1) :
    lift f g h = Quot.lift (fun s ↦ match s with | Sum.inl x => f x | Sum.inr y => g y) (by
      rintro _ _ ⟨a⟩
      exact h a) :=
  rfl

@[simp]
theorem lift_inl {Z : Sort*} (f : X → Z) (g : Y → Z) (h : ∀ a : A, f a.1 = g (ζ a).1) (x : X) :
    lift f g h (inl x) = f x :=
  rfl

@[simp]
theorem lift_inr {Z : Sort*} (f : X → Z) (g : Y → Z) (h : ∀ a : A, f a.1 = g (ζ a).1) (y : Y) :
    lift f g h (inr y) = g y :=
  rfl

end GluingPushout

namespace GSystem

variable {G X Y : Type*}

/-- Pushout coupling `(α * β)` on `GluingPushout A B ζ` along a gluing bijection `ζ : A ≃ B`
for multiplicative `$G$-systems` `α : GSystem G X` and `β : GSystem G Y`. -/
@[to_additive addCoupleGlue
/-- Pushout coupling `(α * β)` on `GluingPushout A B ζ` along a gluing bijection `ζ : A ≃ B`
for additive `$G$-systems` `α : GSystem G X` and `β : GSystem G Y`. -/]
noncomputable def coupleGlue [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) : GSystem G (GluingPushout A B ζ) where
  step g := by
    classical
    let gX : X → G := fun x ↦ g (GluingPushout.inl x)
    let gY : Y → G := fun y ↦ g (GluingPushout.inr y)
    exact GluingPushout.lift
      (fun x ↦ if hx : x ∈ A then α.step gX x * β.step gY (ζ ⟨x, hx⟩).1 else α.step gX x)
      (fun y ↦ if hy : y ∈ B then α.step gX (ζ.symm ⟨y, hy⟩).1 * β.step gY y else β.step gY y)
      (fun a ↦ by
        rw [dite_eq_left_of_eq_true (eq_true a.2), dite_eq_left_of_eq_true (eq_true (ζ a).2)]
        have h1 : (⟨a.1, a.2⟩ : A) = a := rfl
        have h2 : ζ.symm ⟨(ζ a).1, (ζ a).2⟩ = a := by
          change ζ.symm (ζ a) = a
          exact ζ.symm_apply_apply a
        rw [h1, h2])

/-- Definitional unfolding of `GSystem.coupleGlue`. -/
@[to_additive addCoupleGlue_def /-- Definitional unfolding of `GSystem.addCoupleGlue`. -/]
theorem coupleGlue_def [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) :
    α.coupleGlue β ζ = ⟨fun g ↦ by
      classical
      let gX : X → G := fun x ↦ g (GluingPushout.inl x)
      let gY : Y → G := fun y ↦ g (GluingPushout.inr y)
      exact GluingPushout.lift
        (fun x ↦ if hx : x ∈ A then α.step gX x * β.step gY (ζ ⟨x, hx⟩).1 else α.step gX x)
        (fun y ↦ if hy : y ∈ B then α.step gX (ζ.symm ⟨y, hy⟩).1 * β.step gY y else β.step gY y)
        (fun a ↦ by
          rw [dite_eq_left_of_eq_true (eq_true a.2), dite_eq_left_of_eq_true (eq_true (ζ a).2)]
          have h1 : (⟨a.1, a.2⟩ : A) = a := rfl
          have h2 : ζ.symm ⟨(ζ a).1, (ζ a).2⟩ = a := by
            change ζ.symm (ζ a) = a
            exact ζ.symm_apply_apply a
          rw [h1, h2])⟩ :=
  rfl

@[to_additive (attr := simp) addCoupleGlue_apply_inl_of_notMem]
theorem coupleGlue_apply_inl_of_notMem [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) (g : GluingPushout A B ζ → G) {x : X} (hx : x ∉ A) :
    (α.coupleGlue β ζ).step g (GluingPushout.inl x) =
      α.step (fun x' ↦ g (GluingPushout.inl x')) x := by
  rw [coupleGlue_def]
  dsimp only
  rw [GluingPushout.lift_inl, dite_eq_right_of_eq_false (eq_false hx)]

@[to_additive (attr := simp) addCoupleGlue_apply_inl_of_mem]
theorem coupleGlue_apply_inl_of_mem [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) (g : GluingPushout A B ζ → G) {x : X} (hx : x ∈ A) :
    (α.coupleGlue β ζ).step g (GluingPushout.inl x) =
      α.step (fun x' ↦ g (GluingPushout.inl x')) x *
        β.step (fun y' ↦ g (GluingPushout.inr y')) (ζ ⟨x, hx⟩).1 := by
  rw [coupleGlue_def]
  dsimp only
  rw [GluingPushout.lift_inl, dite_eq_left_of_eq_true (eq_true hx)]

@[to_additive (attr := simp) addCoupleGlue_apply_inr_of_mem]
theorem coupleGlue_apply_inr_of_mem [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) (g : GluingPushout A B ζ → G) {y : Y} (hy : y ∈ B) :
    (α.coupleGlue β ζ).step g (GluingPushout.inr y) =
      α.step (fun x' ↦ g (GluingPushout.inl x')) (ζ.symm ⟨y, hy⟩).1 *
        β.step (fun y' ↦ g (GluingPushout.inr y')) y := by
  rw [coupleGlue_def]
  dsimp only
  rw [GluingPushout.lift_inr, dite_eq_left_of_eq_true (eq_true hy)]

@[to_additive (attr := simp) addCoupleGlue_apply_inr_of_notMem]
theorem coupleGlue_apply_inr_of_notMem [Mul G] (α : GSystem G X) (β : GSystem G Y)
    {A : Set X} {B : Set Y} (ζ : A ≃ B) (g : GluingPushout A B ζ → G) {y : Y} (hy : y ∉ B) :
    (α.coupleGlue β ζ).step g (GluingPushout.inr y) =
      β.step (fun y' ↦ g (GluingPushout.inr y')) y := by
  rw [coupleGlue_def]
  dsimp only
  rw [GluingPushout.lift_inr, dite_eq_right_of_eq_false (eq_false hy)]

end GSystem

end GluingPushout

/-! ### 7. Reducibility and Emergence -/

namespace GSystem

section ReducibilityEmergence

variable {Z G : Type*}

/-- A multiplicative `$G$-system` `sys` on `Z` is reducible to a cover `{X, Y}` (`X ∪ Y = univ`)
if `sys = coupleCover X Y hcov α β` for some `α : GSystem G X` and `β : GSystem G Y`. -/
@[to_additive IsAddReducible
/-- An additive `$G$-system` `sys` on `Z` is reducible to a cover `{X, Y}` (`X ∪ Y = univ`)
if `sys = addCoupleCover X Y hcov α β` for some `α : GSystem G X` and `β : GSystem G Y`. -/]
def IsReducible [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) : Prop :=
  ∃ (α : GSystem G X) (β : GSystem G Y), sys = coupleCover X Y hcov α β

/-- Definitional unfolding of `GSystem.IsReducible`. -/
@[to_additive isAddReducible_def /-- Definitional unfolding of `GSystem.IsAddReducible`. -/]
theorem isReducible_def [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) :
    sys.IsReducible X Y hcov =
      (∃ (α : GSystem G X) (β : GSystem G Y), sys = coupleCover X Y hcov α β) :=
  rfl

/-- Equivalence characterization of `GSystem.IsReducible`. -/
@[to_additive isAddReducible_iff /-- Equivalence characterization of `GSystem.IsAddReducible`. -/]
theorem isReducible_iff [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) :
    sys.IsReducible X Y hcov ↔
      ∃ (α : GSystem G X) (β : GSystem G Y), sys = coupleCover X Y hcov α β :=
  Iff.rfl

/-- A multiplicative `$G$-system` `sys` on `Z` is emergent (or supervenient) over `{X, Y}` if its
transition function is a nonempty finite composition `γ₁ ∘ ... ∘ γₖ` of transition functions of
systems reducible to `{X, Y}`. -/
@[to_additive IsAddEmergent
/-- An additive `$G$-system` `sys` on `Z` is emergent (or supervenient) over `{X, Y}` if its
transition function is a nonempty finite composition `γ₁ ∘ ... ∘ γₖ` of transition functions of
systems additively reducible to `{X, Y}`. -/]
def IsEmergent [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) : Prop :=
  ∃ l : List (GSystem G Z), l ≠ [] ∧ (∀ γ ∈ l, γ.IsReducible X Y hcov) ∧
    sys.step = (l.map GSystem.step).foldr (· ∘ ·) id

/-- Definitional unfolding of `GSystem.IsEmergent`. -/
@[to_additive isAddEmergent_def /-- Definitional unfolding of `GSystem.IsAddEmergent`. -/]
theorem isEmergent_def [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) :
    sys.IsEmergent X Y hcov =
      (∃ l : List (GSystem G Z), l ≠ [] ∧ (∀ γ ∈ l, γ.IsReducible X Y hcov) ∧
        sys.step = (l.map GSystem.step).foldr (· ∘ ·) id) :=
  rfl

/-- Equivalence characterization of `GSystem.IsEmergent`. -/
@[to_additive isAddEmergent_iff /-- Equivalence characterization of `GSystem.IsAddEmergent`. -/]
theorem isEmergent_iff [Mul G] (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) :
    sys.IsEmergent X Y hcov ↔
      ∃ l : List (GSystem G Z), l ≠ [] ∧ (∀ γ ∈ l, γ.IsReducible X Y hcov) ∧
        sys.step = (l.map GSystem.step).foldr (· ∘ ·) id :=
  Iff.rfl

end ReducibilityEmergence

/-! ### 8. Dependence -/

section Dependence

variable {G X : Type*}

/-- Dependence over `C ⊆ G^X`: `A` determines `B` over `C` in `sys` (written
`sys ⊨_C =(A; B)`) when any two states `g₀, g₁ ∈ C` agreeing on `A` have `sys.step g₀` and
`sys.step g₁` agreeing on `B`. -/
def ModelsDepOn (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) : Prop :=
  ∀ ⦃g₀ g₁ : X → G⦄, g₀ ∈ C → g₁ ∈ C → A.EqOn g₀ g₁ → B.EqOn (sys.step g₀) (sys.step g₁)

/-- Definitional unfolding of `GSystem.ModelsDepOn`. -/
theorem modelsDepOn_def (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.ModelsDepOn C A B =
      (∀ ⦃g₀ g₁ : X → G⦄, g₀ ∈ C → g₁ ∈ C → A.EqOn g₀ g₁ → B.EqOn (sys.step g₀) (sys.step g₁)) :=
  rfl

/-- Negated-existential characterization of `GSystem.ModelsDepOn`: there are no `g₀, g₁ ∈ C`
agreeing on `A` whose transitions disagree on `B`. -/
theorem modelsDepOn_iff_not_exists (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.ModelsDepOn C A B ↔
      ¬ ∃ g₀ ∈ C, ∃ g₁ ∈ C, A.EqOn g₀ g₁ ∧ ¬ B.EqOn (sys.step g₀) (sys.step g₁) := by
  constructor
  · rintro h ⟨g₀, hg₀, g₁, hg₁, hA, hB⟩
    exact hB (h hg₀ hg₁ hA)
  · intro h g₀ g₁ hg₀ hg₁ hA
    by_contra hB
    exact h ⟨g₀, hg₀, g₁, hg₁, hA, hB⟩

/-- Restriction characterization of `GSystem.ModelsDepOn`. -/
theorem modelsDepOn_iff_restrictSet (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.ModelsDepOn C A B ↔
      ∀ ⦃g₀ g₁ : X → G⦄, g₀ ∈ C → g₁ ∈ C → restrictSet A g₀ = restrictSet A g₁ →
        restrictSet B (sys.step g₀) = restrictSet B (sys.step g₁) := by
  simp only [modelsDepOn_def, ← eqOn_iff_restrictSet_eq]

/-- Global dependence: `A` determines `B` in `sys` (written `sys ⊨ =(A; B)`) when `sys.ModelsDepOn
Set.univ A B`. -/
def ModelsDep (sys : GSystem G X) (A B : Set X) : Prop :=
  sys.ModelsDepOn Set.univ A B

/-- Definitional unfolding of `GSystem.ModelsDep`. -/
theorem modelsDep_def (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep A B = sys.ModelsDepOn Set.univ A B :=
  rfl

/-- Direct universal characterization of `GSystem.ModelsDep`. -/
theorem modelsDep_iff (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep A B ↔ ∀ ⦃g₀ g₁ : X → G⦄, A.EqOn g₀ g₁ → B.EqOn (sys.step g₀) (sys.step g₁) := by
  constructor
  · intro h g₀ g₁ hA
    exact h (Set.mem_univ g₀) (Set.mem_univ g₁) hA
  · intro h g₀ _ g₁ _ hA
    exact h hA

/-- Negated-existential characterization of `GSystem.ModelsDep`. -/
theorem modelsDep_iff_not_exists (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep A B ↔
      ¬ ∃ g₀ g₁ : X → G, A.EqOn g₀ g₁ ∧ ¬ B.EqOn (sys.step g₀) (sys.step g₁) := by
  rw [modelsDep_def, modelsDepOn_iff_not_exists]
  simp only [Set.mem_univ, true_and]

/-- Restriction characterization of `GSystem.ModelsDep`. -/
theorem modelsDep_iff_restrictSet (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep A B ↔
      ∀ ⦃g₀ g₁ : X → G⦄, restrictSet A g₀ = restrictSet A g₁ →
        restrictSet B (sys.step g₀) = restrictSet B (sys.step g₁) := by
  simp only [modelsDep_iff, ← eqOn_iff_restrictSet_eq]

end Dependence

/-! ### 9. Substitution and Causality -/

section SubstitutionAndCausality

variable {G X : Type*}

/-- Intervention substitution `g[s / S]` replacing `g` by `s` on `S` and preserving `g` on
`Sᶜ`. -/
noncomputable def subst (g : X → G) (S : Set X) (s : S → G) : X → G := by
  classical
  exact fun x ↦ if hx : x ∈ S then s ⟨x, hx⟩ else g x

/-- Definitional unfolding of `GSystem.subst`. -/
theorem subst_def (g : X → G) (S : Set X) (s : S → G) :
    subst g S s = by
      classical
      exact fun x ↦ if hx : x ∈ S then s ⟨x, hx⟩ else g x :=
  rfl

@[simp]
theorem subst_of_mem (g : X → G) (S : Set X) (s : S → G) {x : X} (hx : x ∈ S) :
    subst g S s x = s ⟨x, hx⟩ := by
  classical
  change (if h : x ∈ S then s ⟨x, h⟩ else g x) = s ⟨x, hx⟩
  exact dite_eq_left_of_eq_true (eq_true hx)

@[simp]
theorem subst_of_notMem (g : X → G) (S : Set X) (s : S → G) {x : X} (hx : x ∉ S) :
    subst g S s x = g x := by
  classical
  change (if h : x ∈ S then s ⟨x, h⟩ else g x) = g x
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- `subst g S s` agrees with `g` outside `S`. -/
theorem eqOn_subst_compl (g : X → G) (S : Set X) (s : S → G) :
    Sᶜ.EqOn (subst g S s) g := by
  intro x hx
  exact subst_of_notMem g S s hx

@[simp]
theorem restrictSet_subst (g : X → G) (S : Set X) (s : S → G) :
    restrictSet S (subst g S s) = s := by
  funext x
  exact subst_of_mem g S s x.2

@[simp]
theorem subst_restrictSet (g : X → G) (S : Set X) :
    subst g S (restrictSet S g) = g := by
  funext x
  classical
  by_cases hx : x ∈ S <;> simp [hx]

@[simp]
theorem subst_subst (g : X → G) (S : Set X) (s₁ s₂ : S → G) :
    subst (subst g S s₁) S s₂ = subst g S s₂ := by
  funext x
  classical
  by_cases hx : x ∈ S <;> simp [hx]

/-- Causal influence over `C ⊆ G^X`: `A` causally influences `B` in `C` in `sys` (written
`sys ⊨_C c(A, B)`) when for every `g ∈ C` there exists an intervention `s : A → G` changing
`sys.step g` on `B`. -/
def CausallyInfluencesOn (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) : Prop :=
  ∀ g ∈ C, ∃ s : A → G, ¬ B.EqOn (sys.step g) (sys.step (subst g A s))

/-- Definitional unfolding of `GSystem.CausallyInfluencesOn`. -/
theorem causallyInfluencesOn_def (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.CausallyInfluencesOn C A B =
      (∀ g ∈ C, ∃ s : A → G, ¬ B.EqOn (sys.step g) (sys.step (subst g A s))) :=
  rfl

/-- Equivalence characterization of `GSystem.CausallyInfluencesOn`. -/
theorem causallyInfluencesOn_iff (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.CausallyInfluencesOn C A B ↔
      ∀ g ∈ C, ∃ s : A → G, ¬ B.EqOn (sys.step g) (sys.step (subst g A s)) :=
  Iff.rfl

/-- Restriction characterization of `GSystem.CausallyInfluencesOn`. -/
theorem causallyInfluencesOn_iff_restrictSet (sys : GSystem G X) (C : Set (X → G))
    (A B : Set X) :
    sys.CausallyInfluencesOn C A B ↔
      ∀ g ∈ C, ∃ s : A → G,
        restrictSet B (sys.step g) ≠ restrictSet B (sys.step (subst g A s)) := by
  simp only [causallyInfluencesOn_def, eqOn_iff_restrictSet_eq]

/-- Global causal influence: `A` causally influences `B` in `sys` when `sys.CausallyInfluencesOn
Set.univ A B`. -/
def CausallyInfluences (sys : GSystem G X) (A B : Set X) : Prop :=
  sys.CausallyInfluencesOn Set.univ A B

/-- Definitional unfolding of `GSystem.CausallyInfluences`. -/
theorem causallyInfluences_def (sys : GSystem G X) (A B : Set X) :
    sys.CausallyInfluences A B = sys.CausallyInfluencesOn Set.univ A B :=
  rfl

/-- Direct universal characterization of `GSystem.CausallyInfluences`. -/
theorem causallyInfluences_iff (sys : GSystem G X) (A B : Set X) :
    sys.CausallyInfluences A B ↔
      ∀ g : X → G, ∃ s : A → G, ¬ B.EqOn (sys.step g) (sys.step (subst g A s)) := by
  simp [causallyInfluences_def, causallyInfluencesOn_iff]

end SubstitutionAndCausality

end GSystem

end Papers.arxiv_2501_04125
