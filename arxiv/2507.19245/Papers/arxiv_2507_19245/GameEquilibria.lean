module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, Taylan Alpay,
   "Transfinite Fixed Points in Alpay Algebra as Ordinal Game Equilibria in Dependent Type
   Theory", arXiv:2507.19245, https://arxiv.org/abs/2507.19245. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19245.TransfiniteFixedPoint
public import CslibFrontier.GameTheory.Strategic.Potential
public import Mathlib.CategoryTheory.Endofunctor.Algebra

/-!
# Ordinal Game Equilibria, Nested Semantic Games, and Categorical Fixed Points

This module formalizes Section 2.3, Section 3 (Theorem 3.1, `Semantic Convergence Game Theorem`,
`main.tex:135-137`), the two-player best-response equilibrium bridge of Section 4 (`main.tex:229`),
the Monderer–Shapley potential-game bridge (`main.tex:117, 260`) via
`CslibFrontier.GameTheory.Strategic.Potential`, and the categorical Lambek fixed-point
characterization (`main.tex:119, 141`) via `Mathlib.CategoryTheory.Endofunctor.Algebra`.

## Main results

* `Papers.arxiv_2507_19245.isTwoPlayerEquilibrium_iff_isFixedPt_joint` and
  `Papers.arxiv_2507_19245.isTwoPlayerEquilibrium_iff_comp`: equivalence between two-player
  best-response equilibria and fixed points (`main.tex:229`).
* `Papers.arxiv_2507_19245.isCompleteSemanticEquilibrium_iff_reduced`: reduction of a nested
  multi-layer semantic game to the global operator `reducedGlobalOp` (`main.tex:131`).
* `Papers.arxiv_2507_19245.semantic_convergence_game_exists`,
  `Papers.arxiv_2507_19245.semantic_convergence_game_empty_state_counterexample`,
  `Papers.arxiv_2507_19245.semantic_convergence_game_uniqueness_counterexample`,
  `Papers.arxiv_2507_19245.semantic_convergence_game_theorem`,
  `Papers.arxiv_2507_19245.semantic_convergence_game_banach`, and
  `Papers.arxiv_2507_19245.semantic_convergence_game_nested_banach`: Theorem 3.1
  (`Semantic Convergence Game Theorem`, `main.tex:135-137`) across unary-discrepancy existence
  (with empty-state and uniqueness counterexamples), well-founded pairwise ordinal contraction,
  Banach contraction, and coupled nested Banach sub-games.
* `Papers.arxiv_2507_19245.potentialGame_transfinite_convergence`: convergence of deterministic
  improvement dynamics on finite generalized ordinal potential `Cslib.GameTheory.CostGame`s to
  pure Nash equilibria (`main.tex:117, 260`).
* `Papers.arxiv_2507_19245.lambekInitialAlgebraIso` and
  `Papers.arxiv_2507_19245.lambekTerminalCoalgebraIso`: categorical fixed points `F(A) ≅ A`
  for initial `F`-algebras and terminal `F`-coalgebras (`main.tex:119, 141`).
-/

public section

namespace Papers.arxiv_2507_19245

universe u v w

section TwoPlayerEquilibrium

/-- Two-player best-response equilibrium `(xA, xB)` (`xA = pA xB ∧ xB = pB xA`) is equivalent to
being a fixed point of the joint step operator `(xA, xB) ↦ (pA xB, pB xA)` (`main.tex:229`). -/
theorem isTwoPlayerEquilibrium_iff_isFixedPt_joint {A B : Type*} {pA : B → A} {pB : A → B}
    {p : A × B} :
    IsTwoPlayerEquilibrium pA pB p ↔ Function.IsFixedPt (twoPlayerJointStep pA pB) p := by
  rcases p with ⟨xA, xB⟩
  rw [isTwoPlayerEquilibrium_iff]
  constructor
  · rintro ⟨hA, hB⟩
    change twoPlayerJointStep pA pB (xA, xB) = (xA, xB)
    rw [twoPlayerJointStep_mk, ← hA, ← hB]
  · intro hfix
    have heq : (pA xB, pB xA) = (xA, xB) := by
      simpa [twoPlayerJointStep_mk] using hfix.eq
    exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

/-- Two-player best-response equilibrium `(xA, xB)` is equivalent to `xA` being a fixed point of
the composed best-response map `pA ∘ pB` with `xB = pB xA` (`main.tex:229`). -/
theorem isTwoPlayerEquilibrium_iff_comp {A B : Type*} {pA : B → A} {pB : A → B}
    {xA : A} {xB : B} :
    IsTwoPlayerEquilibrium pA pB (xA, xB) ↔
      Function.IsFixedPt (pA ∘ pB) xA ∧ xB = pB xA := by
  rw [isTwoPlayerEquilibrium_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, hB⟩
    change pA (pB xA) = xA
    rw [← hB, ← hA]
  · rintro ⟨hfix, hB⟩
    refine ⟨?_, hB⟩
    rw [hB]
    exact hfix.eq.symm

end TwoPlayerEquilibrium

section NestedSemanticGames

/-- Given unique inner sub-game equilibria `hSub`, a pair `(x, y)` is a complete semantic
equilibrium iff `x` is a fixed point of the reduced global operator `Φ = reducedGlobalOp` and
`y = subgameEquilibrium inner hSub x` (`main.tex:131, 135-137`). -/
theorem isCompleteSemanticEquilibrium_iff_reduced {S T : Type*} {phiExt : S → T → S}
    {inner : S → T → T} (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y)
    {x : S} {y : T} :
    IsCompleteSemanticEquilibrium phiExt inner (x, y) ↔
      Function.IsFixedPt (reducedGlobalOp phiExt inner hSub) x ∧
        y = subgameEquilibrium inner hSub x := by
  rw [isCompleteSemanticEquilibrium_iff]
  constructor
  · rintro ⟨hOut, hIn⟩
    have hy : y = subgameEquilibrium inner hSub x := subgameEquilibrium_eq inner hSub hIn
    refine ⟨?_, hy⟩
    change reducedGlobalOp phiExt inner hSub x = x
    rw [reducedGlobalOp_apply, ← hy]
    exact hOut
  · rintro ⟨hOut, hy⟩
    subst hy
    refine ⟨?_, subgameEquilibrium_isFixedPt inner hSub x⟩
    simpa [reducedGlobalOp_apply] using hOut.eq

/-- **Theorem 3.1 (`Semantic Convergence Game Theorem`, `main.tex:135-137`, existence under
unary well-founded discrepancy)**:
Assume (1) each sub-game `inner x` has a unique equilibrium `y*(x)`, and (2) the reduced global
operator `Φ = reducedGlobalOp phiExt inner hSub` is progressive with respect to a well-founded
discrepancy `(M, r, d)`. Then from any initial state `x₀ : S`, the ordinal iteration stabilizes
at some `Ω < Ordinal.omega0` to a fixed point `x_infty` forming a complete semantic equilibrium
`(x_infty, y*(x_infty))`. -/
theorem semantic_convergence_game_exists {S : Type u} {T : Type v} {M : Type w}
    {phiExt : S → T → S} {inner : S → T → T}
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y)
    {r : M → M → Prop} {d : S → M} (hr : WellFounded r)
    (hProg : IsProgressive (reducedGlobalOp phiExt inner hSub) r d) (x₀ : S) :
    ∃ Ω : Ordinal.{u}, Ω < Ordinal.omega0 ∧
      let Φ := reducedGlobalOp phiExt inner hSub
      let x_infty := discreteTransfiniteIter.{u} Φ x₀ Ω
      Function.IsFixedPt Φ x_infty ∧
        IsStableIter (discreteTransfiniteIter.{u} Φ x₀) x_infty ∧
        IsCompleteSemanticEquilibrium phiExt inner
          (x_infty, subgameEquilibrium inner hSub x_infty) := by
  obtain ⟨Ω, hΩlt, hfix, _, hStab⟩ :=
    formal_transfinite_fixed_point_exists.{u} hr hProg x₀
  refine ⟨Ω, hΩlt, hfix, hStab, ?_⟩
  exact (isCompleteSemanticEquilibrium_iff_reduced hSub).mpr ⟨hfix, rfl⟩

/-- **Counterexample to uniqueness in Theorem 3.1 under unary discrepancy (`main.tex:135-139`)**:
When Condition (2) is read as a unary well-founded discrepancy `d : S → ℕ` (even satisfying
`d x = 0 ↔ Φ x = x`), Condition (1) (unique inner sub-game equilibria) and Condition (2) do not
ensure a unique complete semantic equilibrium: both `(0, 0)` and `(1, 1)` are equilibria. -/
theorem semantic_convergence_game_uniqueness_counterexample :
    ∃ (phiExt : ℕ → ℕ → ℕ) (inner : ℕ → ℕ → ℕ)
      (hSub : ∀ x : ℕ, ∃! y : ℕ, Function.IsFixedPt (inner x) y)
      (d : ℕ → ℕ),
      IsProgressive (reducedGlobalOp phiExt inner hSub) (· < ·) d ∧
      (∀ x : ℕ, d x = 0 ↔ Function.IsFixedPt (reducedGlobalOp phiExt inner hSub) x) ∧
      IsCompleteSemanticEquilibrium phiExt inner (0, 0) ∧
      IsCompleteSemanticEquilibrium phiExt inner (1, 1) ∧
      ((0 : ℕ), (0 : ℕ)) ≠ (1, 1) ∧
      ¬ ∃! p : ℕ × ℕ, IsCompleteSemanticEquilibrium phiExt inner p := by
  let phiExt : ℕ → ℕ → ℕ := fun _ y ↦ clampOneStep y
  let inner : ℕ → ℕ → ℕ := fun x _ ↦ x
  have hSub : ∀ x : ℕ, ∃! y : ℕ, Function.IsFixedPt (inner x) y := by
    intro x
    exact ⟨x, rfl, fun y hy ↦ hy.eq.symm⟩
  have hsubEq : ∀ x : ℕ, subgameEquilibrium inner hSub x = x := by
    intro x
    exact (subgameEquilibrium_eq inner hSub (y := x) rfl).symm
  have hred : ∀ x : ℕ, reducedGlobalOp phiExt inner hSub x = clampOneStep x := by
    intro x
    rw [reducedGlobalOp_apply, hsubEq x]
  let d : ℕ → ℕ := fun n ↦ n - 1
  refine ⟨phiExt, inner, hSub, d, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · rw [isProgressive_iff]
    intro x hx
    rw [hred x] at hx ⊢
    match x with
    | 0 => exact absurd clampOneStep_zero hx
    | 1 => exact absurd clampOneStep_one hx
    | k + 2 =>
      simp only [clampOneStep_add_two, d]
      omega
  · intro x
    change d x = 0 ↔ reducedGlobalOp phiExt inner hSub x = x
    rw [hred x]
    match x with
    | 0 => simp [d]
    | 1 => simp [d]
    | k + 2 =>
      simp only [clampOneStep_add_two, d]
      constructor <;> intro h <;> omega
  · exact isCompleteSemanticEquilibrium_iff.mpr ⟨clampOneStep_zero, rfl⟩
  · exact isCompleteSemanticEquilibrium_iff.mpr ⟨clampOneStep_one, rfl⟩
  · rintro ⟨p, -, hp⟩
    have h0 : ((0 : ℕ), (0 : ℕ)) = p :=
      hp (0, 0) (isCompleteSemanticEquilibrium_iff.mpr ⟨clampOneStep_zero, rfl⟩)
    have h1 : ((1 : ℕ), (1 : ℕ)) = p :=
      hp (1, 1) (isCompleteSemanticEquilibrium_iff.mpr ⟨clampOneStep_one, rfl⟩)
    exact (by decide : ((0 : ℕ), (0 : ℕ)) ≠ (1, 1)) (h0.trans h1.symm)

/-- **Nonemptiness necessity for Theorem 3.1 (`main.tex:135-137`)**:
On the empty outer state space `S = PEmpty` (with `T = PEmpty`), Condition (1) (unique inner
sub-game equilibria) and Condition (2) (both `IsProgressive` and `IsPairwiseContractive`) hold
vacuously, yet no complete semantic equilibrium exists; an initial state `x₀ : S` (or `[Nonempty
S]`) is therefore required. -/
theorem semantic_convergence_game_empty_state_counterexample :
    ∃ (phiExt : PEmpty → PEmpty → PEmpty) (inner : PEmpty → PEmpty → PEmpty)
      (hSub : ∀ x : PEmpty, ∃! y : PEmpty, Function.IsFixedPt (inner x) y),
      IsProgressive (reducedGlobalOp phiExt inner hSub) ((· < ·) : ℕ → ℕ → Prop)
        PEmpty.elim ∧
      IsPairwiseContractive (reducedGlobalOp phiExt inner hSub) ((· < ·) : ℕ → ℕ → Prop)
        (fun x _ ↦ PEmpty.elim x) ∧
      ¬ ∃ p : PEmpty × PEmpty, IsCompleteSemanticEquilibrium phiExt inner p := by
  let phiExt : PEmpty → PEmpty → PEmpty := fun x _ ↦ x
  let inner : PEmpty → PEmpty → PEmpty := fun _ y ↦ y
  let hSub : ∀ x : PEmpty, ∃! y : PEmpty, Function.IsFixedPt (inner x) y :=
    fun x ↦ PEmpty.elim x
  refine ⟨phiExt, inner, hSub, isProgressive_iff.mpr fun x ↦ PEmpty.elim x,
    isPairwiseContractive_iff.mpr fun x ↦ PEmpty.elim x, fun ⟨⟨x, _⟩, _⟩ ↦ PEmpty.elim x⟩

/-- **Theorem 3.1 (`Semantic Convergence Game Theorem`, `main.tex:135-137`, well-founded pairwise
ordinal-contraction form)**:
Assume (1) every inner sub-game `inner x` has a unique equilibrium `y*(x)`, and (2) the reduced
global operator `Φ = reducedGlobalOp phiExt inner hSub` is pairwise contractive with respect to
a well-founded relation `r` and discrepancy `d : S → S → M`. Then on any nonempty state space `S`,
there exists a **unique** complete semantic equilibrium `p_infty = (x_infty, y*(x_infty))`, and
for every starting state `x₀ : S`, `discreteTransfiniteIter Φ x₀` stabilizes at `x_infty` at some
ordinal `Ω < Ordinal.omega0`. -/
theorem semantic_convergence_game_theorem {S : Type u} {T : Type v} {M : Type w}
    [Nonempty S] {phiExt : S → T → S} {inner : S → T → T}
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y)
    {r : M → M → Prop} {d : S → S → M} (hr : WellFounded r)
    (hContr : IsPairwiseContractive (reducedGlobalOp phiExt inner hSub) r d) :
    ∃! p_infty : S × T,
      IsCompleteSemanticEquilibrium phiExt inner p_infty ∧
      ∀ x₀ : S, ∃ Ω : Ordinal.{u}, Ω < Ordinal.omega0 ∧
        discreteTransfiniteIter.{u} (reducedGlobalOp phiExt inner hSub) x₀ Ω = p_infty.1 ∧
        IsStableIter (discreteTransfiniteIter.{u} (reducedGlobalOp phiExt inner hSub) x₀)
          p_infty.1 := by
  obtain ⟨x_infty, ⟨hfix, _, hAll⟩, hUniq⟩ :=
    formal_transfinite_fixed_point_unique_of_pairwiseContractive.{u} hr hContr
  let y_infty := subgameEquilibrium inner hSub x_infty
  refine ⟨(x_infty, y_infty), ⟨(isCompleteSemanticEquilibrium_iff_reduced hSub).mpr ⟨hfix, rfl⟩,
    hAll⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hEq, _⟩
  obtain ⟨hxfix, hy⟩ := (isCompleteSemanticEquilibrium_iff_reduced hSub).mp hEq
  have hirr : Std.Irrefl r := ⟨fun a ha ↦ hr.asymmetric a a ha ha⟩
  have hx : x = x_infty := hContr.fixedPoint_unique hirr hxfix hfix
  subst hx
  exact Prod.ext rfl hy

/-- **Theorem 3.1 (`Semantic Convergence Game Theorem`, `main.tex:135-137`, metric Banach form)**:
Assume (1) each sub-game `inner x` has a unique equilibrium `y*(x)`, and (2) the reduced global
operator `Φ = reducedGlobalOp phiExt inner hSub` is a Banach contraction `ContractingWith K Φ`
on a nonempty complete metric space `S`. Then `topologicalTransfiniteIter Φ x₀` converges at
limit ordinal `Ordinal.omega0` to the unique fixed point `x* = hf.fixedPoint Φ`, remains stable
for all `β ≥ Ordinal.omega0`, and `(x*, y*(x*))` is the **unique** complete semantic
equilibrium. -/
theorem semantic_convergence_game_banach {S : Type u} {T : Type v}
    [MetricSpace S] [CompleteSpace S] [Nonempty S]
    {phiExt : S → T → S} {inner : S → T → T}
    (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y)
    {K : NNReal} (hf : ContractingWith K (reducedGlobalOp phiExt inner hSub)) :
    let Φ := reducedGlobalOp phiExt inner hSub
    let x_infty := hf.fixedPoint Φ
    let y_infty := subgameEquilibrium inner hSub x_infty
    IsCompleteSemanticEquilibrium phiExt inner (x_infty, y_infty) ∧
      (∀ p : S × T, IsCompleteSemanticEquilibrium phiExt inner p → p = (x_infty, y_infty)) ∧
      (∀ x₀ : S, topologicalTransfiniteIter.{u} Φ x₀ Ordinal.omega0 = x_infty ∧
        IsStableIter (topologicalTransfiniteIter.{u} Φ x₀) x_infty) := by
  let Φ := reducedGlobalOp phiExt inner hSub
  let x_infty := hf.fixedPoint Φ
  let y_infty := subgameEquilibrium inner hSub x_infty
  have hfix : Function.IsFixedPt Φ x_infty := hf.fixedPoint_isFixedPt
  refine ⟨(isCompleteSemanticEquilibrium_iff_reduced hSub).mpr ⟨hfix, rfl⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩ hEq
    obtain ⟨hxfix, hy⟩ := (isCompleteSemanticEquilibrium_iff_reduced hSub).mp hEq
    have hx : x = x_infty := hf.fixedPoint_unique hxfix
    subst hx
    exact Prod.ext rfl hy
  · intro x₀
    obtain ⟨hω, _, hStab, _, _, _⟩ :=
      formal_transfinite_fixed_point_unique_of_contracting.{u} hf x₀
    exact ⟨hω, hStab⟩

/-- **Nested Banach Semantic Convergence Game Theorem (`main.tex:127, 131, 135-137`)**:
If every inner sub-game `inner x` on a nonempty complete metric space `T` is a `K_in`-contraction
varying `L_ctx`-Lipschitzly in the outer context `x`, and the outer update `phiExt` satisfies a
joint Lipschitz bound `L_x * d(x₁, x₂) + L_y * d(y₁, y₂)` with effective contraction factor
`L_x + L_y * L_ctx / (1 - K_in) ≤ K_out < 1`, then:
(1) every inner sub-game admits a unique equilibrium `hSub`,
(2) the reduced global operator `Φ = reducedGlobalOp phiExt inner hSub` is a `K_out`-contraction,
and (3) the topological transfinite iteration converges at `Ordinal.omega0` to the unique complete
semantic equilibrium `(x_infty, y_infty)`. -/
theorem semantic_convergence_game_nested_banach {S : Type u} {T : Type v}
    [MetricSpace S] [CompleteSpace S] [Nonempty S]
    [MetricSpace T] [CompleteSpace T] [Nonempty T]
    {phiExt : S → T → S} {inner : S → T → T}
    {K_in L_ctx L_x L_y K_out : NNReal}
    (hInner : ∀ x : S, ContractingWith K_in (inner x))
    (hCtx : ∀ x₁ x₂ : S, ∀ y : T, dist (inner x₁ y) (inner x₂ y) ≤ (L_ctx : ℝ) * dist x₁ x₂)
    (hExt : ∀ x₁ x₂ : S, ∀ y₁ y₂ : T,
      dist (phiExt x₁ y₁) (phiExt x₂ y₂) ≤
        (L_x : ℝ) * dist x₁ x₂ + (L_y : ℝ) * dist y₁ y₂)
    (hKout : K_out < 1)
    (hBound : (L_x : ℝ) + (L_y : ℝ) * (L_ctx : ℝ) / (1 - (K_in : ℝ)) ≤ (K_out : ℝ)) :
    ∃ (hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y)
      (hPhi : ContractingWith K_out (reducedGlobalOp phiExt inner hSub)),
      let Φ := reducedGlobalOp phiExt inner hSub
      let x_infty := hPhi.fixedPoint Φ
      let y_infty := subgameEquilibrium inner hSub x_infty
      IsCompleteSemanticEquilibrium phiExt inner (x_infty, y_infty) ∧
        (∀ p : S × T, IsCompleteSemanticEquilibrium phiExt inner p → p = (x_infty, y_infty)) ∧
        (∀ x₀ : S, topologicalTransfiniteIter.{u} Φ x₀ Ordinal.omega0 = x_infty ∧
          IsStableIter (topologicalTransfiniteIter.{u} Φ x₀) x_infty) := by
  have hSub : ∀ x : S, ∃! y : T, Function.IsFixedPt (inner x) y := by
    intro x
    exact ⟨(hInner x).fixedPoint (inner x), (hInner x).fixedPoint_isFixedPt,
      fun y hy ↦ (hInner x).fixedPoint_unique hy⟩
  have hsubEq : ∀ x : S, subgameEquilibrium inner hSub x = (hInner x).fixedPoint (inner x) := by
    intro x
    exact (subgameEquilibrium_eq inner hSub (hInner x).fixedPoint_isFixedPt).symm
  have hPhi : ContractingWith K_out (reducedGlobalOp phiExt inner hSub) := by
    refine ⟨hKout, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    rw [reducedGlobalOp_apply, reducedGlobalOp_apply, hsubEq x₁, hsubEq x₂]
    have hY : dist ((hInner x₁).fixedPoint (inner x₁)) ((hInner x₂).fixedPoint (inner x₂)) ≤
        ((L_ctx : ℝ) * dist x₁ x₂) / (1 - (K_in : ℝ)) :=
      (hInner x₁).fixedPoint_lipschitz_in_map (hInner x₂) (fun z ↦ hCtx x₁ x₂ z)
    have hstep1 := hExt x₁ x₂ ((hInner x₁).fixedPoint (inner x₁))
      ((hInner x₂).fixedPoint (inner x₂))
    have hLy_nonneg : (0 : ℝ) ≤ (L_y : ℝ) := L_y.coe_nonneg
    have hdist_nonneg : (0 : ℝ) ≤ dist x₁ x₂ := dist_nonneg
    calc
      dist (phiExt x₁ ((hInner x₁).fixedPoint (inner x₁)))
          (phiExt x₂ ((hInner x₂).fixedPoint (inner x₂)))
        ≤ (L_x : ℝ) * dist x₁ x₂ +
            (L_y : ℝ) * (((L_ctx : ℝ) * dist x₁ x₂) / (1 - (K_in : ℝ))) :=
          le_trans hstep1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left hY hLy_nonneg))
      _ = ((L_x : ℝ) + (L_y : ℝ) * (L_ctx : ℝ) / (1 - (K_in : ℝ))) * dist x₁ x₂ := by
          ring
      _ ≤ (K_out : ℝ) * dist x₁ x₂ :=
          mul_le_mul_of_nonneg_right hBound hdist_nonneg
  exact ⟨hSub, hPhi, semantic_convergence_game_banach.{u, v} hSub hPhi⟩

end NestedSemanticGames

section PotentialGameBridge

/-- A deterministic improvement rule `phi` for a strategic cost game `G` fixes every pure Nash
equilibrium and performs a strict unilateral improvement step (`G.Improves (phi s) s`) from
every non-equilibrium profile (`main.tex:117, 260`). -/
@[nolint defsWithUnderscore]
def IsImprovementRule {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (G : Cslib.GameTheory.CostGame ι S) (phi : (∀ i, S i) → (∀ i, S i)) : Prop :=
  (∀ s, G.IsPureNash s → phi s = s) ∧ (∀ s, ¬ G.IsPureNash s → G.Improves (phi s) s)

/-- Characterization of `IsImprovementRule`. -/
theorem isImprovementRule_iff {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : Cslib.GameTheory.CostGame ι S} {phi : (∀ i, S i) → (∀ i, S i)} :
    IsImprovementRule G phi ↔
      (∀ s, G.IsPureNash s → phi s = s) ∧ (∀ s, ¬ G.IsPureNash s → G.Improves (phi s) s) :=
  Iff.rfl

/-- **Fixed point `≃` Pure Nash Equilibrium (`main.tex:93, 117, 260`)**:
For any deterministic improvement rule `phi` on a strategic `Cslib.GameTheory.CostGame`, the
fixed points of `phi` (semantic equilibria) coincide with the pure Nash equilibria of `G`. -/
theorem isFixedPt_iff_isPureNash {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : Cslib.GameTheory.CostGame ι S} {phi : (∀ i, S i) → (∀ i, S i)}
    (hRule : IsImprovementRule G phi) {s : ∀ i, S i} :
    Function.IsFixedPt phi s ↔ G.IsPureNash s := by
  constructor
  · intro hfix
    by_contra hnot
    have himp : G.Improves (phi s) s := hRule.2 s hnot
    rw [hfix.eq] at himp
    rcases himp with ⟨i, _, _, hlt⟩
    exact lt_irrefl _ hlt
  · intro hNash
    exact hRule.1 s hNash

/-- Every deterministic improvement rule is progressive with respect to `G.Improves`. -/
theorem isImprovementRule_isProgressive {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : Cslib.GameTheory.CostGame ι S} {phi : (∀ i, S i) → (∀ i, S i)}
    (hRule : IsImprovementRule G phi) :
    IsProgressive phi G.Improves id := by
  rw [isProgressive_iff]
  intro s hs
  apply hRule.2 s
  intro hNash
  exact hs (hRule.1 s hNash)

/-- **Potential-game transfinite convergence (`main.tex:117, 260`, via `CslibFrontier`)**:
For any strategic cost game `G` with finitely many profiles admitting a generalized ordinal
potential `Φ` (Monderer–Shapley 1996, via `CslibFrontier.GameTheory.Strategic.Potential`), every
deterministic improvement rule `phi` is progressive under the well-founded improvement relation
`G.Improves` and its ordinal iteration `discreteTransfiniteIter phi s₀` stabilizes from any
starting profile `s₀` to a pure Nash equilibrium `s*` at some stage `Ω < Ordinal.omega0`. -/
theorem potentialGame_transfinite_convergence {ι : Type u} {S : ι → Type v} [DecidableEq ι]
    [Finite (∀ i, S i)] {G : Cslib.GameTheory.CostGame ι S}
    {Φ : (∀ i, S i) → ℝ} (hPot : G.IsGeneralizedOrdinalPotential Φ)
    {phi : (∀ i, S i) → (∀ i, S i)} (hRule : IsImprovementRule G phi) (s₀ : ∀ i, S i) :
    ∃ Ω : Ordinal.{max u v}, Ω < Ordinal.omega0 ∧
      let s_infty := discreteTransfiniteIter.{max u v} phi s₀ Ω
      G.IsPureNash s_infty ∧
        IsSemanticEquilibrium phi s_infty ∧
        IsStableIter (discreteTransfiniteIter.{max u v} phi s₀) s_infty := by
  have hwf : WellFounded G.Improves :=
    Cslib.GameTheory.CostGame.hasFIP_iff_wellFounded.mp hPot.hasFIP
  obtain ⟨Ω, hΩlt, hfix, hEq, hStab⟩ :=
    formal_transfinite_fixed_point_exists.{max u v} hwf (isImprovementRule_isProgressive hRule) s₀
  exact ⟨Ω, hΩlt, (isFixedPt_iff_isPureNash hRule).mp hfix, hEq, hStab⟩

end PotentialGameBridge

section CategoricalLambek

open CategoryTheory

/-- **Lambek's Lemma for initial `F`-algebras (`main.tex:119, 141`)**:
If `(A, A.str : F.obj A.a ⟶ A.a)` is an initial `F`-algebra in a category `C`, then its
structure map is an isomorphism `F.obj A.a ≅ A.a` (a categorical fixed point up to iso). -/
@[nolint defsWithUnderscore]
noncomputable def lambekInitialAlgebraIso {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    F.obj A.a ≅ A.a :=
  have : IsIso A.str := Endofunctor.Algebra.Initial.str_isIso hA
  asIso A.str

/-- The forward morphism of `lambekInitialAlgebraIso` is the algebra structure map `A.str`. -/
@[simp]
theorem lambekInitialAlgebraIso_hom {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    (lambekInitialAlgebraIso hA).hom = A.str := by
  rfl

/-- Any two initial `F`-algebras have canonically isomorphic underlying carrier objects,
witnessing categorical uniqueness of the initial fixed point (`main.tex:125, 141`). -/
@[nolint defsWithUnderscore]
noncomputable def lambekInitialAlgebraUniqueIso {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {A B : Endofunctor.Algebra F} (hA : Limits.IsInitial A) (hB : Limits.IsInitial B) :
    A.a ≅ B.a :=
  (Endofunctor.Algebra.forget F).mapIso (hA.uniqueUpToIso hB)

/-- **Dual Lambek's Lemma for terminal `F`-coalgebras (`main.tex:125, 141`)**:
If `(V, V.str : V.V ⟶ F.obj V.V)` is a terminal `F`-coalgebra, then `V.V ≅ F.obj V.V`. -/
@[nolint defsWithUnderscore]
noncomputable def lambekTerminalCoalgebraIso {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {V : Endofunctor.Coalgebra F} (hV : Limits.IsTerminal V) :
    V.V ≅ F.obj V.V :=
  have : IsIso V.str := Endofunctor.Coalgebra.Terminal.str_isIso hV
  asIso V.str

/-- The forward morphism of `lambekTerminalCoalgebraIso` is the coalgebra structure map
`V.str`. -/
@[simp]
theorem lambekTerminalCoalgebraIso_hom {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {V : Endofunctor.Coalgebra F} (hV : Limits.IsTerminal V) :
    (lambekTerminalCoalgebraIso hV).hom = V.str := by
  rfl

end CategoricalLambek

end Papers.arxiv_2507_19245
