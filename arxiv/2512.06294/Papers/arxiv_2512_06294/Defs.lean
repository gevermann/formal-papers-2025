module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.JumpLyapunov
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stochastic Reaction Networks, Chemical Master Equation, and Markov Generators

Core definitions and algebraic identities for Stochastic Reaction Networks (SRNs) on discrete
species-count vectors `Fin N → ℕ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.displaceState`, `shiftDiff`, `shiftRatio`: stoichiometric state
  displacement and forward difference / ratio operators `Δ_ζ` and `Π_ζ`.
* `Papers.arxiv_2512_06294.StochasticReactionNetwork`: reaction network carrier with reactant
  and product stoichiometric vectors and boundary-admissible state-dependent propensities.
* `Papers.arxiv_2512_06294.StochasticReactionNetwork.rateMatrix`,
  `StochasticReactionNetwork.forwardOperator`, `StochasticReactionNetwork.generator`: transition
  rate matrix `ℚ`, Chemical Master Equation operator, and Markov backward generator `𝔸` (built on
  `ProbabilityTheory.jumpOp`).
* `Papers.arxiv_2512_06294.StochasticReactionNetwork.generator_sq`: discrete product / carré du
  champ identity `𝔸(f²) = 2 f 𝔸f + ∑_k λ_k (Δ_{ζ_k} f)²`.
* `Papers.arxiv_2512_06294.StochasticReactionNetwork.l2Pairing_generator_eq_forwardOperator`:
  adjointness `⟨𝔸f, p⟩ = ⟨f, ℚp⟩` and vanishing stationary generator expectation.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:reaction_graph`), (`eq:infinit_def_generator`), (`eq:cme`),
  (`eq:def_generator`), (`eq:second_part_shadow`), and (`eq:tavc_product_rule`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open ProbabilityTheory
open scoped BigOperators

section Displacement

/-- Whether displacing a discrete abundance vector `x : Fin N → ℕ` by `ζ : Fin N → ℤ` keeps all
species counts nonnegative. -/
def IsNonnegDisplaced {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) : Prop :=
  ∀ i : Fin N, 0 ≤ (x i : ℤ) + ζ i

theorem isNonnegDisplaced_def {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) :
    IsNonnegDisplaced x ζ = ∀ i : Fin N, 0 ≤ (x i : ℤ) + ζ i := by rfl

@[simp]
theorem isNonnegDisplaced_iff {N : ℕ} {x : Fin N → ℕ} {ζ : Fin N → ℤ} :
    IsNonnegDisplaced x ζ ↔ ∀ i : Fin N, 0 ≤ (x i : ℤ) + ζ i := by rfl

/-- Computable decidability of `IsNonnegDisplaced` over finite species index `Fin N`. -/
instance instDecidableIsNonnegDisplaced {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) :
    Decidable (IsNonnegDisplaced x ζ) :=
  decidable_of_iff (∀ i : Fin N, 0 ≤ (x i : ℤ) + ζ i) isNonnegDisplaced_iff.symm

theorem isNonnegDisplaced_zero {N : ℕ} (x : Fin N → ℕ) :
    IsNonnegDisplaced x 0 := by
  intro i
  simp

/-- Displaces a species-count state `x : Fin N → ℕ` by a stoichiometric vector `ζ : Fin N → ℤ`,
truncating negative coordinates to `0` outside the physical orthant. -/
def displaceState {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) : Fin N → ℕ :=
  fun i ↦ ((x i : ℤ) + ζ i).toNat

theorem displaceState_def {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) :
    displaceState x ζ = fun i ↦ ((x i : ℤ) + ζ i).toNat := by rfl

@[simp]
theorem displaceState_apply {N : ℕ} (x : Fin N → ℕ) (ζ : Fin N → ℤ) (i : Fin N) :
    displaceState x ζ i = ((x i : ℤ) + ζ i).toNat := by rfl

@[simp]
theorem displaceState_zero {N : ℕ} (x : Fin N → ℕ) :
    displaceState x 0 = x := by
  ext i
  simp

/-- On admissible displacements `x + ζ ≥ 0`, `displaceState x ζ` embeds into `ℤ^N` as exact vector
addition `x + ζ`. -/
theorem coe_displaceState_of_nonneg {N : ℕ} {x : Fin N → ℕ} {ζ : Fin N → ℤ}
    (h : IsNonnegDisplaced x ζ) (i : Fin N) :
    (displaceState x ζ i : ℤ) = (x i : ℤ) + ζ i :=
  Int.toNat_of_nonneg (h i)

/-- Exact correspondence between `(x : ℤ^N) + ζ = y` and inverse displacement `y - ζ = x`. -/
theorem int_add_eq_iff_displaceState {N : ℕ} {x y : Fin N → ℕ} {ζ : Fin N → ℤ} :
    ((fun i ↦ (x i : ℤ) + ζ i) = fun i ↦ (y i : ℤ)) ↔
      IsNonnegDisplaced y (-ζ) ∧ x = displaceState y (-ζ) := by
  constructor
  · intro h
    have hi : ∀ i, (x i : ℤ) + ζ i = (y i : ℤ) := congr_fun h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.neg_apply]
      have h1 : (y i : ℤ) + -ζ i = (x i : ℤ) := by linarith [hi i]
      rw [h1]
      exact Int.natCast_nonneg (x i)
    · ext i
      have h1 : (y i : ℤ) + (-ζ) i = (x i : ℤ) := by
        simp only [Pi.neg_apply]
        linarith [hi i]
      rw [displaceState_apply, h1, Int.toNat_natCast]
  · rintro ⟨hy, rfl⟩
    ext i
    have h1 := coe_displaceState_of_nonneg hy i
    simp only [Pi.neg_apply] at h1
    linarith

/-- Forward stoichiometric difference operator `Δ_ζ f(x) = f(x + ζ) - f(x)`. -/
def shiftDiff {N : ℕ} {α : Type*} [Sub α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α)
    (x : Fin N → ℕ) : α :=
  f (displaceState x ζ) - f x

theorem shiftDiff_def {N : ℕ} {α : Type*} [Sub α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α) :
    shiftDiff ζ f = fun x ↦ f (displaceState x ζ) - f x := by rfl

@[simp]
theorem shiftDiff_apply {N : ℕ} {α : Type*} [Sub α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α)
    (x : Fin N → ℕ) :
    shiftDiff ζ f x = f (displaceState x ζ) - f x := by rfl

theorem shiftDiff_const {N : ℕ} {α : Type*} [AddGroup α] (ζ : Fin N → ℤ) (c : α)
    (x : Fin N → ℕ) :
    shiftDiff ζ (fun _ ↦ c) x = 0 :=
  sub_self c

theorem shiftDiff_add {N : ℕ} {α : Type*} [AddCommGroup α] (ζ : Fin N → ℤ)
    (f g : (Fin N → ℕ) → α) (x : Fin N → ℕ) :
    shiftDiff ζ (fun y ↦ f y + g y) x = shiftDiff ζ f x + shiftDiff ζ g x := by
  simp only [shiftDiff_apply]
  abel

theorem shiftDiff_sub {N : ℕ} {α : Type*} [AddCommGroup α] (ζ : Fin N → ℤ)
    (f g : (Fin N → ℕ) → α) (x : Fin N → ℕ) :
    shiftDiff ζ (fun y ↦ f y - g y) x = shiftDiff ζ f x - shiftDiff ζ g x := by
  simp only [shiftDiff_apply]
  abel

theorem shiftDiff_smul {N : ℕ} {R α : Type*} [Ring R] [AddCommGroup α] [Module R α]
    (ζ : Fin N → ℤ) (c : R) (f : (Fin N → ℕ) → α) (x : Fin N → ℕ) :
    shiftDiff ζ (fun y ↦ c • f y) x = c • shiftDiff ζ f x := by
  simp only [shiftDiff_apply, smul_sub]

theorem shiftDiff_sq {N : ℕ} (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    shiftDiff ζ (fun y ↦ f y ^ 2) x =
      2 * f x * shiftDiff ζ f x + (shiftDiff ζ f x) ^ 2 := by
  simp only [shiftDiff_apply]
  ring

/-- Forward stoichiometric ratio operator `Π_ζ f(x) = f(x + ζ) / f(x)`. -/
def shiftRatio {N : ℕ} {α : Type*} [Div α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α)
    (x : Fin N → ℕ) : α :=
  f (displaceState x ζ) / f x

theorem shiftRatio_def {N : ℕ} {α : Type*} [Div α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α) :
    shiftRatio ζ f = fun x ↦ f (displaceState x ζ) / f x := by rfl

@[simp]
theorem shiftRatio_apply {N : ℕ} {α : Type*} [Div α] (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → α)
    (x : Fin N → ℕ) :
    shiftRatio ζ f x = f (displaceState x ζ) / f x := by rfl

theorem shiftRatio_sub_one {N : ℕ} (ζ : Fin N → ℤ) {f : (Fin N → ℕ) → ℝ} {x : Fin N → ℕ}
    (hx : f x ≠ 0) :
    shiftRatio ζ f x - 1 = shiftDiff ζ f x / f x := by
  simp only [shiftRatio_apply, shiftDiff_apply, sub_div, div_self hx]

theorem shiftDiff_log {N : ℕ} (ζ : Fin N → ℤ) {f : (Fin N → ℕ) → ℝ} {x : Fin N → ℕ}
    (hx : 0 < f x) (hx' : 0 < f (displaceState x ζ)) :
    shiftDiff ζ (fun y ↦ Real.log (f y)) x = Real.log (shiftRatio ζ f x) := by
  simp only [shiftDiff_apply, shiftRatio_apply]
  rw [Real.log_div hx'.ne' hx.ne']

end Displacement

section ReactionNetwork

/-- A Stochastic Reaction Network (SRN) with `N` species and `M` reaction channels on discrete
abundance space `Fin N → ℕ`, specified by reactant vectors `ν_{·k}`, product vectors `ν'_{·k}`,
and nonnegative state-dependent propensities `λ_k(x)` that vanish whenever reaction `k` would
drive a species count below zero. -/
@[ext]
structure StochasticReactionNetwork (N M : ℕ) where
  /-- Reactant stoichiometric count `ν_{i,k}` consumed in species `i` by reaction `k`. -/
  reactant : Fin M → Fin N → ℕ
  /-- Product stoichiometric count `ν'_{i,k}` produced in species `i` by reaction `k`. -/
  product : Fin M → Fin N → ℕ
  /-- State-dependent reaction propensity (rate/intensity) `λ_k(x)`. -/
  propensity : Fin M → (Fin N → ℕ) → ℝ
  /-- Propensities are nonnegative at every discrete state. -/
  propensity_nonneg : ∀ k x, 0 ≤ propensity k x
  /-- Boundary admissibility: if `x_i + (ν'_{i,k} - ν_{i,k}) < 0` for some species `i`, then
  reaction `k` has zero propensity at state `x`. -/
  propensity_eq_zero_of_neg :
    ∀ k x i, (x i : ℤ) + ((product k i : ℤ) - (reactant k i : ℤ)) < 0 → propensity k x = 0

namespace StochasticReactionNetwork

variable {N M : ℕ} (net : StochasticReactionNetwork N M)

/-- Net stoichiometric vector `ζ_k = ν'_{·k} - ν_{·k} ∈ ℤ^N` of reaction channel `k`. -/
def stoich (k : Fin M) (i : Fin N) : ℤ :=
  (net.product k i : ℤ) - (net.reactant k i : ℤ)

theorem stoich_def (k : Fin M) :
    net.stoich k = fun i ↦ (net.product k i : ℤ) - (net.reactant k i : ℤ) := by rfl

@[simp]
theorem stoich_apply (k : Fin M) (i : Fin N) :
    net.stoich k i = (net.product k i : ℤ) - (net.reactant k i : ℤ) := by rfl

/-- Post-reaction state `x + ζ_k` reached when reaction `k` fires from `x`. -/
def jumpTarget (k : Fin M) (x : Fin N → ℕ) : Fin N → ℕ :=
  displaceState x (net.stoich k)

theorem jumpTarget_def (k : Fin M) :
    net.jumpTarget k = fun x ↦ displaceState x (net.stoich k) := by rfl

@[simp]
theorem jumpTarget_apply (k : Fin M) (x : Fin N → ℕ) :
    net.jumpTarget k x = displaceState x (net.stoich k) := by rfl

/-- Positive propensity at `x` implies the post-jump state `x + ζ_k` lies in `ℕ^N`. -/
theorem isNonnegDisplaced_of_propensity_pos {k : Fin M} {x : Fin N → ℕ}
    (hpos : 0 < net.propensity k x) :
    IsNonnegDisplaced x (net.stoich k) := by
  intro i
  by_contra hlt
  push Not at hlt
  have hzero := net.propensity_eq_zero_of_neg k x i hlt
  linarith

theorem coe_jumpTarget_of_propensity_pos {k : Fin M} {x : Fin N → ℕ}
    (hpos : 0 < net.propensity k x) (i : Fin N) :
    (net.jumpTarget k x i : ℤ) = (x i : ℤ) + net.stoich k i :=
  coe_displaceState_of_nonneg (net.isNonnegDisplaced_of_propensity_pos hpos) i

/-- Set of reaction channels `𝒯_{x → x'}` displacing state `x` to state `x'` in `ℤ^N`. -/
def transitionReactions (x y : Fin N → ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun k ↦ ∀ i : Fin N, (x i : ℤ) + net.stoich k i = (y i : ℤ)

theorem transitionReactions_def (x y : Fin N → ℕ) :
    net.transitionReactions x y =
      Finset.univ.filter fun k ↦
        ∀ i : Fin N, (x i : ℤ) + net.stoich k i = (y i : ℤ) := by rfl

@[simp]
theorem mem_transitionReactions {x y : Fin N → ℕ} {k : Fin M} :
    k ∈ net.transitionReactions x y ↔
      ((fun i ↦ (x i : ℤ) + net.stoich k i) = fun i ↦ (y i : ℤ)) := by
  simp [transitionReactions, funext_iff]

/-- Transition rate matrix `ℚ` (`eq:infinit_def_generator`) indexed directly by discrete states
`x, y : Fin N → ℕ`. -/
def rateMatrix (x y : Fin N → ℕ) : ℝ :=
  if x = y then -∑ k : Fin M, net.propensity k x
  else ∑ k ∈ net.transitionReactions x y, net.propensity k x

theorem rateMatrix_def (x y : Fin N → ℕ) :
    net.rateMatrix x y =
      if x = y then -∑ k : Fin M, net.propensity k x
      else ∑ k ∈ net.transitionReactions x y, net.propensity k x := by rfl

@[simp]
theorem rateMatrix_diag (x : Fin N → ℕ) :
    net.rateMatrix x x = -∑ k : Fin M, net.propensity k x := by
  simp [rateMatrix]

theorem rateMatrix_of_ne {x y : Fin N → ℕ} (hxy : x ≠ y) :
    net.rateMatrix x y = ∑ k ∈ net.transitionReactions x y, net.propensity k x := by
  simp [rateMatrix, hxy]

/-- Chemical Master Equation (Kolmogorov forward) operator `ℚ` acting on state distributions
`p : (Fin N → ℕ) → ℝ` (`eq:cme`). -/
def forwardOperator (p : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) : ℝ :=
  ∑ k : Fin M,
    ((if IsNonnegDisplaced y (-net.stoich k) then
        net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
      else 0) - net.propensity k y * p y)

theorem forwardOperator_def (p : (Fin N → ℕ) → ℝ) :
    net.forwardOperator p =
      fun y ↦ ∑ k : Fin M,
        ((if IsNonnegDisplaced y (-net.stoich k) then
            net.propensity k (displaceState y (-net.stoich k)) *
              p (displaceState y (-net.stoich k))
          else 0) - net.propensity k y * p y) := by rfl

@[simp]
theorem forwardOperator_apply (p : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) :
    net.forwardOperator p y =
      ∑ k : Fin M,
        ((if IsNonnegDisplaced y (-net.stoich k) then
            net.propensity k (displaceState y (-net.stoich k)) *
              p (displaceState y (-net.stoich k))
          else 0) - net.propensity k y * p y) := by rfl

theorem forwardOperator_zero (y : Fin N → ℕ) :
    net.forwardOperator 0 y = 0 := by
  simp [forwardOperator_apply]

/-- When all stoichiometric vectors are nonzero (`ζ_k ≠ 0`), the Chemical Master Equation operator
equals the convergent matrix-distribution product `∑'_x p(x) ℚ_{x,y}` for every `p`. -/
theorem forwardOperator_eq_tsum_rateMatrix (hζ : ∀ k : Fin M, net.stoich k ≠ 0)
    (p : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) :
    Summable (fun x ↦ p x * net.rateMatrix x y) ∧
      net.forwardOperator p y = ∑' x, p x * net.rateMatrix x y := by
  classical
  let S : Finset (Fin N → ℕ) :=
    insert y (Finset.univ.image fun k : Fin M ↦ displaceState y (-net.stoich k))
  have hsupp : ∀ x ∉ S, p x * net.rateMatrix x y = 0 := by
    intro x hx
    have hxy : x ≠ y := fun h ↦ hx (h ▸ Finset.mem_insert_self y _)
    rw [rateMatrix_of_ne net hxy]
    suffices net.transitionReactions x y = ∅ by simp [this]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_transitionReactions, int_add_eq_iff_displaceState] at hk
    exact hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)
      |> fun hm ↦ hk.2 ▸ hm))
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  have hy_mem : y ∈ S := Finset.mem_insert_self y _
  rw [← Finset.add_sum_erase S _ hy_mem, rateMatrix_diag]
  have h_off :
      ∑ x ∈ S.erase y, p x * net.rateMatrix x y =
        ∑ k : Fin M,
          if IsNonnegDisplaced y (-net.stoich k) then
            net.propensity k (displaceState y (-net.stoich k)) *
              p (displaceState y (-net.stoich k))
          else 0 := by
    have hrew : ∀ x ∈ S.erase y,
        p x * net.rateMatrix x y =
          ∑ k : Fin M, if k ∈ net.transitionReactions x y then p x * net.propensity k x else 0 := by
      intro x hx
      have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
      rw [rateMatrix_of_ne net hxy, Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext k
      simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : IsNonnegDisplaced y (-net.stoich k)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      let x₀ := displaceState y (-net.stoich k)
      have hx₀_ne : x₀ ≠ y := by
        intro hEq
        apply hζ k
        ext i
        have h1 := coe_displaceState_of_nonneg hk i
        simp only [Pi.neg_apply, Pi.zero_apply] at h1 ⊢
        have h2 : (displaceState y (-net.stoich k) i : ℤ) = (y i : ℤ) := by
          exact congr_arg Int.ofNat (congr_fun hEq i)
        linarith
      have hx₀_mem : x₀ ∈ S.erase y :=
        Finset.mem_erase.mpr ⟨hx₀_ne, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
      rw [Finset.sum_eq_single x₀]
      · have htr : k ∈ net.transitionReactions x₀ y := by
          rw [mem_transitionReactions, int_add_eq_iff_displaceState]
          exact ⟨hk, rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h htr).elim, mul_comm]
      · intro x _ hxx₀
        rw [ite_eq_right_iff.mpr]
        intro htr
        rw [mem_transitionReactions, int_add_eq_iff_displaceState] at htr
        exact (hxx₀ htr.2).elim
      · intro hnot
        exact (hnot hx₀_mem).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun htr ↦ ?_
      rw [mem_transitionReactions, int_add_eq_iff_displaceState] at htr
      exact (hk htr.1).elim
  rw [h_off, forwardOperator_apply, Finset.sum_sub_distrib]
  have hdiag : p y * -∑ k : Fin M, net.propensity k y =
      -∑ k : Fin M, net.propensity k y * p y := by
    rw [mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  linarith

/-- Continuous-time Markov jump generator `𝔸f(x) = ∑_{k=1}^M λ_k(x) (f(x + ζ_k) - f(x))`
(`eq:def_generator`), defined canonically via `ProbabilityTheory.jumpOp`. -/
noncomputable def generator (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) : ℝ :=
  ProbabilityTheory.jumpOp net.jumpTarget net.propensity f x

theorem generator_def (f : (Fin N → ℕ) → ℝ) :
    net.generator f = ProbabilityTheory.jumpOp net.jumpTarget net.propensity f := by rfl

@[simp]
theorem generator_apply (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.generator f x = ∑ k : Fin M, net.propensity k x * shiftDiff (net.stoich k) f x := by
  simp [generator, ProbabilityTheory.jumpOp_apply, shiftDiff_apply]

theorem generator_const (c : ℝ) (x : Fin N → ℕ) :
    net.generator (fun _ ↦ c) x = 0 := by
  simp [generator_apply]

theorem generator_zero (x : Fin N → ℕ) :
    net.generator 0 x = 0 :=
  net.generator_const 0 x

theorem generator_add (f g : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.generator (fun y ↦ f y + g y) x = net.generator f x + net.generator g x := by
  simpa [generator] using
    congr_fun (ProbabilityTheory.jumpOp_add net.jumpTarget net.propensity f g) x

theorem generator_sub (f g : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.generator (fun y ↦ f y - g y) x = net.generator f x - net.generator g x := by
  simpa [generator] using
    congr_fun (ProbabilityTheory.jumpOp_sub net.jumpTarget net.propensity f g) x

theorem generator_smul (c : ℝ) (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.generator (fun y ↦ c * f y) x = c * net.generator f x := by
  simpa [generator] using
    congr_fun (ProbabilityTheory.jumpOp_smul net.jumpTarget net.propensity c f) x

/-- Product rule / carré du champ identity for the SRN generator (`eq:var_part1_bis`,
`eq:tavc_product_rule`): `𝔸(f²)(x) = 2 f(x) 𝔸f(x) + ∑_{k=1}^M λ_k(x) (Δ_{ζ_k} f(x))²`. -/
theorem generator_sq (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.generator (fun y ↦ f y ^ 2) x =
      2 * f x * net.generator f x +
        ∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) f x) ^ 2 := by
  have h1 := ProbabilityTheory.bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp
    net.jumpTarget net.propensity f x
  have h2 := ProbabilityTheory.bilinearCarreDuChamp_self_eq net.generator f x
  have h3 := ProbabilityTheory.two_mul_jumpCarreDuChamp_eq net.jumpTarget net.propensity f x
  simp only [jumpTarget_apply, ← shiftDiff_apply] at h3
  change bilinearCarreDuChamp net.generator f f x = _ at h1
  have hpow : (f ^ 2 : (Fin N → ℕ) → ℝ) = fun y ↦ f y ^ 2 := rfl
  rw [hpow] at h2
  linarith

/-- Complex-linear extension of the Markov generator `𝔸` to complex-valued functions
`φ : (Fin N → ℕ) → ℂ` (used for complex eigenfunctions in Section `supp_section:sdnet`). -/
def complexGenerator (φ : (Fin N → ℕ) → ℂ) (x : Fin N → ℕ) : ℂ :=
  ∑ k : Fin M, (net.propensity k x : ℂ) * shiftDiff (net.stoich k) φ x

theorem complexGenerator_def (φ : (Fin N → ℕ) → ℂ) :
    net.complexGenerator φ =
      fun x ↦ ∑ k : Fin M, (net.propensity k x : ℂ) * shiftDiff (net.stoich k) φ x := by rfl

@[simp]
theorem complexGenerator_apply (φ : (Fin N → ℕ) → ℂ) (x : Fin N → ℕ) :
    net.complexGenerator φ x =
      ∑ k : Fin M, (net.propensity k x : ℂ) * shiftDiff (net.stoich k) φ x := by rfl

theorem complexGenerator_ofReal (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.complexGenerator (fun y ↦ (f y : ℂ)) x = (net.generator f x : ℂ) := by
  simp [complexGenerator_apply, generator_apply, shiftDiff_apply]

end StochasticReactionNetwork

/-- Standard counting-measure pairing `⟨f, g⟩ = ∑'_{x ∈ ℕ^N} f(x) g(x)` (`eq:2361`). -/
noncomputable def l2Pairing {N : ℕ} (f g : (Fin N → ℕ) → ℝ) : ℝ :=
  ∑' x : Fin N → ℕ, f x * g x

theorem l2Pairing_def {N : ℕ} (f g : (Fin N → ℕ) → ℝ) :
    l2Pairing f g = ∑' x : Fin N → ℕ, f x * g x := by rfl

/-- Adjointness `⟨𝔸f, p⟩ = ⟨f, ℚp⟩` (`𝔸* = ℚ`, Section `supp_subsection:srns`,
`eq:second_part_shadow`, and `Proof of eq:tavc`). -/
theorem StochasticReactionNetwork.l2Pairing_generator_eq_forwardOperator {N M : ℕ}
    (net : StochasticReactionNetwork N M) {f p : (Fin N → ℕ) → ℝ}
    (h_post : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * f (net.jumpTarget k x) * p x)
    (h_pre : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * f x * p x) :
    l2Pairing (net.generator f) p = l2Pairing f (net.forwardOperator p) := by
  have hk_lhs : ∀ k : Fin M,
      Summable fun x ↦ net.propensity k x * shiftDiff (net.stoich k) f x * p x := by
    intro k
    have hEq : (fun x ↦ net.propensity k x * shiftDiff (net.stoich k) f x * p x) =
        fun x ↦ net.propensity k x * f (net.jumpTarget k x) * p x -
          net.propensity k x * f x * p x := by
      ext x
      simp only [shiftDiff_apply, jumpTarget_apply]
      ring
    rw [hEq]
    exact (h_post k).sub (h_pre k)
  have hk_inflow : ∀ k : Fin M,
      Summable fun y ↦ f y *
        (if IsNonnegDisplaced y (-net.stoich k) then
          net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
        else 0) := by
    intro k
    let e : {y : Fin N → ℕ // IsNonnegDisplaced y (-net.stoich k)} → Fin N → ℕ :=
      fun y ↦ displaceState y.1 (-net.stoich k)
    have he_inj : Function.Injective e := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hEq
      ext i
      have h1 := coe_displaceState_of_nonneg hy₁ i
      have h2 := coe_displaceState_of_nonneg hy₂ i
      simp only [Pi.neg_apply] at h1 h2
      have h3 : (e ⟨y₁, hy₁⟩ i : ℤ) = (e ⟨y₂, hy₂⟩ i : ℤ) := by rw [hEq]
      exact Nat.cast_injective (by linarith : (y₁ i : ℤ) = (y₂ i : ℤ))
    have hsub : Summable fun y : {y // IsNonnegDisplaced y (-net.stoich k)} ↦
        net.propensity k (e y) * f (net.jumpTarget k (e y)) * p (e y) :=
      (h_post k).comp_injective he_inj
    have htarget : ∀ y : {y // IsNonnegDisplaced y (-net.stoich k)},
        net.jumpTarget k (e y) = y.1 := by
      rintro ⟨y, hy⟩
      ext i
      have h1 := coe_displaceState_of_nonneg hy i
      simp only [Pi.neg_apply] at h1
      have h2 : (e ⟨y, hy⟩ i : ℤ) + net.stoich k i = (y i : ℤ) := by linarith
      rw [StochasticReactionNetwork.jumpTarget_apply, displaceState_apply, h2, Int.toNat_natCast]
    have hsub' : Summable fun y : {y // IsNonnegDisplaced y (-net.stoich k)} ↦
        f y.1 *
          (if IsNonnegDisplaced y.1 (-net.stoich k) then
            net.propensity k (displaceState y.1 (-net.stoich k)) *
              p (displaceState y.1 (-net.stoich k))
          else 0) := by
      refine hsub.congr fun y ↦ ?_
      have hy : IsNonnegDisplaced y.1 (-net.stoich k) := y.2
      rw [htarget y, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
      dsimp [e]
      ring
    exact (Subtype.val_injective.summable_iff fun y hy ↦ by
      have hnot : ¬ IsNonnegDisplaced y (-net.stoich k) := fun h ↦ hy ⟨⟨y, h⟩, rfl⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]).mp hsub'
  have hk_rhs : ∀ k : Fin M,
      Summable fun y ↦ f y *
        ((if IsNonnegDisplaced y (-net.stoich k) then
          net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
        else 0) - net.propensity k y * p y) := by
    intro k
    have hpre' : Summable fun y ↦ f y * (net.propensity k y * p y) :=
      (h_pre k).congr fun y ↦ by ring
    exact ((hk_inflow k).sub hpre').congr fun y ↦ by ring
  unfold l2Pairing
  have hlhs_eq : (fun x ↦ net.generator f x * p x) =
      fun x ↦ ∑ k : Fin M, net.propensity k x * shiftDiff (net.stoich k) f x * p x := by
    ext x
    simp [StochasticReactionNetwork.generator_apply, Finset.sum_mul]
  have hrhs_eq : (fun y ↦ f y * net.forwardOperator p y) =
      fun y ↦ ∑ k : Fin M, f y *
        ((if IsNonnegDisplaced y (-net.stoich k) then
          net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
        else 0) - net.propensity k y * p y) := by
    ext y
    rw [StochasticReactionNetwork.forwardOperator_apply, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq, Summable.tsum_finsetSum fun k _ ↦ hk_lhs k,
    Summable.tsum_finsetSum fun k _ ↦ hk_rhs k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (∑' x, net.propensity k x * shiftDiff (net.stoich k) f x * p x) =
      (∑' x, net.propensity k x * f (net.jumpTarget k x) * p x) -
        ∑' x, net.propensity k x * f x * p x := by
    rw [← (h_post k).tsum_sub (h_pre k)]
    refine tsum_congr fun x ↦ ?_
    simp only [shiftDiff_apply, StochasticReactionNetwork.jumpTarget_apply]
    ring
  have hpre' : Summable fun y ↦ f y * (net.propensity k y * p y) :=
    (h_pre k).congr fun y ↦ by ring
  have h2 : (∑' y, f y *
      ((if IsNonnegDisplaced y (-net.stoich k) then
        net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
      else 0) - net.propensity k y * p y)) =
      (∑' y, f y * (if IsNonnegDisplaced y (-net.stoich k) then
        net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
      else 0)) - ∑' y, f y * (net.propensity k y * p y) := by
    rw [← (hk_inflow k).tsum_sub hpre']
    exact tsum_congr fun y ↦ by ring
  rw [h1, h2]
  have htail : (∑' x, net.propensity k x * f x * p x) = ∑' y, f y * (net.propensity k y * p y) :=
    tsum_congr fun x ↦ by ring
  rw [htail]
  congr 1
  let A : Set (Fin N → ℕ) := {x | IsNonnegDisplaced x (net.stoich k)}
  let B : Set (Fin N → ℕ) := {y | IsNonnegDisplaced y (-net.stoich k)}
  have hA_zero : ∀ x ∉ A, net.propensity k x * f (net.jumpTarget k x) * p x = 0 := by
    intro x hx
    have hnp : ¬ 0 < net.propensity k x := fun hp ↦ hx (net.isNonnegDisplaced_of_propensity_pos hp)
    have h0 : net.propensity k x = 0 := le_antisymm (not_lt.mp hnp) (net.propensity_nonneg k x)
    simp [h0]
  have hB_zero : ∀ y ∉ B, f y *
      (if IsNonnegDisplaced y (-net.stoich k) then
        net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
      else 0) = 0 := by
    intro y hy
    have hy' : ¬ IsNonnegDisplaced y (-net.stoich k) := hy
    rw [ite_eq_right_iff.mpr fun h ↦ (hy' h).elim, mul_zero]
  let eAB : A ≃ B :=
    { toFun := fun x ↦ ⟨displaceState x.1 (net.stoich k), isNonnegDisplaced_iff.mpr fun i ↦ by
        have h1 := coe_displaceState_of_nonneg x.2 i
        simp only [Pi.neg_apply]
        linarith [Int.natCast_nonneg (x.1 i)]⟩
      invFun := fun y ↦ ⟨displaceState y.1 (-net.stoich k), isNonnegDisplaced_iff.mpr fun i ↦ by
        have h1 := coe_displaceState_of_nonneg y.2 i
        simp only [Pi.neg_apply] at h1
        linarith [Int.natCast_nonneg (y.1 i)]⟩
      left_inv := fun x ↦ by
        ext i
        dsimp
        have h1 := coe_displaceState_of_nonneg x.2 i
        have h2 : (displaceState x.1 (net.stoich k) i : ℤ) + (-net.stoich k) i = (x.1 i : ℤ) := by
          simp only [Pi.neg_apply]; linarith
        rw [displaceState_apply, h2, Int.toNat_natCast]
      right_inv := fun y ↦ by
        ext i
        dsimp
        have h1 := coe_displaceState_of_nonneg y.2 i
        simp only [Pi.neg_apply] at h1
        have h2 : (displaceState y.1 (-net.stoich k) i : ℤ) + net.stoich k i = (y.1 i : ℤ) := by
          linarith
        rw [displaceState_apply, h2, Int.toNat_natCast] }
  have htsumA : (∑' x, net.propensity k x * f (net.jumpTarget k x) * p x) =
      ∑' x : A, net.propensity k x.1 * f (net.jumpTarget k x.1) * p x.1 := by
    rw [← tsum_subtype_eq_of_support_subset]
    intro x hx
    by_contra hnot
    exact hx (hA_zero x hnot)
  have htsumB : (∑' y, f y *
      (if IsNonnegDisplaced y (-net.stoich k) then
        net.propensity k (displaceState y (-net.stoich k)) * p (displaceState y (-net.stoich k))
      else 0)) =
      ∑' y : B, f y.1 * (net.propensity k (eAB.symm y).1 * p (eAB.symm y).1) := by
    rw [← tsum_subtype_eq_of_support_subset]
    · refine tsum_congr fun y ↦ ?_
      have hy : IsNonnegDisplaced y.1 (-net.stoich k) := y.2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
      rfl
    · intro y hy
      by_contra hnot
      exact hy (hB_zero y hnot)
  rw [htsumA, htsumB, ← eAB.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [eAB.symm_apply_apply]
  have hj : net.jumpTarget k x.1 = (eAB x).1 := rfl
  rw [hj]
  ring

/-- At stationarity (`ℚπ = 0`), the stationary pairing of `𝔸f` against `π` vanishes
(`eq:second_part_shadow`). -/
theorem StochasticReactionNetwork.l2Pairing_generator_eq_zero_of_stationary {N M : ℕ}
    (net : StochasticReactionNetwork N M) {f π : (Fin N → ℕ) → ℝ}
    (hstat : net.forwardOperator π = 0)
    (h_post : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * f (net.jumpTarget k x) * π x)
    (h_pre : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * f x * π x) :
    l2Pairing (net.generator f) π = 0 := by
  rw [net.l2Pairing_generator_eq_forwardOperator h_post h_pre, hstat]
  simp [l2Pairing]

end ReactionNetwork

end Papers.arxiv_2512_06294
