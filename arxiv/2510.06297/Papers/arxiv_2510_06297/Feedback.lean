module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.Defs
public import Papers.arxiv_2510_06297.GradientDescent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive CER Dynamics and Multi-Channel C2S Feedback

Formalizes primitive Consciousness as Entropy Reduction (CER) subconscious tracking and conscious
readout, finite-step S2C convergence along primitive CER trajectories, single-channel
consciousness-to-subconsciousness (C2S) feedback, multi-channel unintegrated C2S feedback, and
channel-marginal reconciliation for convex subconscious mixtures in the CER model of Yifeng Chen
and J. W. Sanders (`arXiv:2510.06297v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_06297.primitiveSubconscious`,
  `Papers.arxiv_2510_06297.primitiveConscious`,
  `Papers.arxiv_2510_06297.primitiveConsciousLiteral`,
  `Papers.arxiv_2510_06297.primitiveConscious_s2cTiebreakIter_converges`,
  `Papers.arxiv_2510_06297.primitiveConsciousLiteral_s2cIter_converges`: primitive CER
  subconscious convex tracking recurrence, conscious S2C scenario readout, and finite-step
  gradient-descent convergence to the conscious scenario point mass.
- `Papers.arxiv_2510_06297.no_channelFeedback_at_void_of_ne`,
  `Papers.arxiv_2510_06297.no_channelFeedback_at_void_of_eq`,
  `Papers.arxiv_2510_06297.no_literal_channelFeedback_at_void`,
  `Papers.arxiv_2510_06297.channelFeedback`,
  `Papers.arxiv_2510_06297.channelFeedback_unique`: single-channel C2S feedback operator,
  verification of all three defining equations, uniqueness for non-void current patterns, and
  boundary counterexamples at `q = void`.
- `Papers.arxiv_2510_06297.productDist_injective`,
  `Papers.arxiv_2510_06297.c2sFeedback`,
  `Papers.arxiv_2510_06297.c2sFeedback_productDist`,
  `Papers.arxiv_2510_06297.isUnintegrated_c2sFeedback`: injectivity of `productDist`,
  multi-channel C2S feedback via channel marginals, exact product factorization formula, and
  preservation of unintegrated product structure.
- `Papers.arxiv_2510_06297.channelMarginal_trackDist`,
  `Papers.arxiv_2510_06297.channelMarginal_primitiveSubconscious`,
  `Papers.arxiv_2510_06297.c2sFeedback_trackDist`,
  `Papers.arxiv_2510_06297.c2sFeedback_trackDist_productDist`,
  `Papers.arxiv_2510_06297.not_isUnintegrated_trackDist_example`: channel-marginal
  commutation with convex tracking, product-marginal reconciliation, and non-preservation of joint
  unintegratedness under nontrivial multi-channel convex mixtures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.06297v1`, Section 2):
- Subsection 2.7 (`main.tex:219-229`): `primitiveSubconscious`, `primitiveConscious`,
  `primitiveConsciousLiteral`, `primitiveConscious_s2cTiebreakIter_converges`,
  `primitiveConsciousLiteral_s2cIter_converges`.
- Subsection 2.8 (`main.tex:230-249`): Definition 6 (`channelFeedback`,
  `subsetProb_channelFeedback_void_pair`, `subsetProb_channelFeedback_void_of_ne`,
  `subsetProb_channelFeedback_current_of_eq`, `channelFeedback_unique`), Definition 7
  (`c2sFeedback`, `c2sFeedback_productDist`, `isUnintegrated_c2sFeedback`), and convex-tracking
  marginal reconciliation (`channelMarginal_trackDist`, `c2sFeedback_trackDist_productDist`,
  `not_isUnintegrated_trackDist_example`).

## Formalization notes

1. In Definition 6 (`main.tex:239-241`), when the current pattern $q$ equals $\mathtt{void}$ and
   $x_{\{\mathtt{void}\}} > 0$, the pair equation
   $\mathit{cs}_\beta(x, p, \mathtt{void})_{\{\mathtt{void}, \mathtt{void}\}} =
   x_{\{\mathtt{void}, \mathtt{void}\}}$ reduces to
   $\mathit{cs}_\beta(x, p, \mathtt{void})_{\{\mathtt{void}\}} = x_{\{\mathtt{void}\}}$, which
   contradicts $\mathit{cs}_\beta(x, p, \mathtt{void})_{\{\mathtt{void}\}} = 0$ (for
   $\mathtt{void} \neq p$) and $\mathit{cs}_\beta(x, p, \mathtt{void})_{\{\mathtt{void}\}} =
   \beta x_{\{\mathtt{void}\}}$ (for $\mathtt{void} = p$ and $\beta < 1$); see
   `no_channelFeedback_at_void_of_ne`, `no_channelFeedback_at_void_of_eq`, and
   `no_channelFeedback_example_void_house`. Setting `channelFeedback` to the identity at
   `q = voidPat` preserves the pair equation for all `q` and satisfies all three defining
   equations whenever `q ≠ voidPat`.
2. In Subsection 2.8 (`main.tex:248-252`), a nontrivial convex mixture
   $y[t] = \lambda v[t - 1] + (1 - \lambda) x[t - 1]$ of two multi-channel unintegrated product
   distributions on $n \ge 2$ channels need not be unintegrated
   (`not_isUnintegrated_trackDist_example`), whereas Definition 7 states $\mathit{CS}_\beta$ on
   unintegrated products. Defining `c2sFeedback` through single-channel marginals agrees
   identically with Definition 7 on every product distribution (`c2sFeedback_productDist`) and
   equals channelwise feedback on the convexly tracked marginals
   (`c2sFeedback_trackDist_productDist`). See `Papers/arxiv_2510_06297/README.md`
   (Formalization Notes).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Primitive CER subconscious tracking and conscious readout -/

/-- Subconscious tracking trajectory $x[0] = x_0$,
$x[t + 1] = \lambda v[t] + (1 - \lambda) x[t]$ driven by an external distribution stream `v`. -/
noncomputable def primitiveSubconscious {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) : ℕ → StdSimplex ℝ Ω
  | 0 => x₀
  | t + 1 => trackDist lam h0 h1 (v t) (primitiveSubconscious lam h0 h1 x₀ v t)

@[simp, grind =]
theorem primitiveSubconscious_zero {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) :
    primitiveSubconscious lam h0 h1 x₀ v 0 = x₀ := by
  rfl

@[simp, grind =]
theorem primitiveSubconscious_succ {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) :
    primitiveSubconscious lam h0 h1 x₀ v (t + 1) =
      trackDist lam h0 h1 (v t) (primitiveSubconscious lam h0 h1 x₀ v t) := by
  rfl

/-- Pointwise coordinate recurrence for `primitiveSubconscious`. -/
theorem primitiveSubconscious_weights_succ {Ω : Type*} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) (r : Ω) :
    (primitiveSubconscious lam h0 h1 x₀ v (t + 1)).weights r =
      lam * (v t).weights r +
        (1 - lam) * (primitiveSubconscious lam h0 h1 x₀ v t).weights r := by
  simp

/-- Conscious scenario readout trajectory $\mathit{SC}_{w, \varepsilon, \rho}(x[t])$ along
`primitiveSubconscious` using symmetry-breaking S2C descent `s2cTiebreakChoice`. -/
noncomputable def primitiveConscious {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) : Ω :=
  s2cTiebreakChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t)

/-- Unapplied defining equation for `primitiveConscious`. -/
theorem primitiveConscious_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) :
    primitiveConscious w ε ρ lam h0 h1 x₀ v =
      fun t ↦ s2cTiebreakChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) := by
  rfl

@[simp, grind =]
theorem primitiveConscious_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) :
    primitiveConscious w ε ρ lam h0 h1 x₀ v t =
      s2cTiebreakChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) := by
  rfl

/-- Conscious scenario readout trajectory along `primitiveSubconscious` using the literal
discrete S2C simulation `s2cChoice`. -/
noncomputable def primitiveConsciousLiteral {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) : Ω :=
  s2cChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t)

/-- Unapplied defining equation for `primitiveConsciousLiteral`. -/
theorem primitiveConsciousLiteral_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) :
    primitiveConsciousLiteral w ε ρ lam h0 h1 x₀ v =
      fun t ↦ s2cChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) := by
  rfl

@[simp, grind =]
theorem primitiveConsciousLiteral_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) :
    primitiveConsciousLiteral w ε ρ lam h0 h1 x₀ v t =
      s2cChoice w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) := by
  rfl

/-- Under nonnegative subset weights, injective tie-breaking perturbation `ε`, and negative
descent speed `ρ < 0`, the tie-breaking S2C trajectory at time `t` along `primitiveSubconscious`
terminates in finitely many steps at the point-mass distribution of `primitiveConscious`. -/
theorem primitiveConscious_s2cTiebreakIter_converges {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} (hε : Function.Injective ε)
    {ρ : ℝ} (hρ : ρ < 0) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      s2cTiebreakIter w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) k =
        StdSimplex.single (primitiveConscious w ε ρ lam h0 h1 x₀ v t) := by
  rw [primitiveConscious_apply]
  exact s2cTiebreakIter_eventually_eq_s2cTiebreakChoice hw hε hρ
    (primitiveSubconscious lam h0 h1 x₀ v t)

/-- Under nonnegative subset weights, negative descent speed `ρ < 0`, and active-face
nonstationarity of non-determined iterates at time `t`, the literal discrete S2C trajectory
along `primitiveSubconscious` terminates in finitely many steps at the point-mass distribution
of `primitiveConsciousLiteral`. -/
theorem primitiveConsciousLiteral_s2cIter_converges {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ)
    {ρ : ℝ} (hρ : ρ < 0) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ Ω) (v : ℕ → StdSimplex ℝ Ω) (t : ℕ)
    (hnonstat : ∀ k,
      ¬ IsDetermined (s2cIter w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) k) →
        normalizeOn (s2cGrad w ε (s2cIter w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) k))
          (activeSupport (s2cIter w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) k)) ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      s2cIter w ε ρ (primitiveSubconscious lam h0 h1 x₀ v t) k =
        StdSimplex.single (primitiveConsciousLiteral w ε ρ lam h0 h1 x₀ v t) := by
  rw [primitiveConsciousLiteral_apply]
  exact s2cIter_eventually_eq_s2cChoice hw hρ
    (primitiveSubconscious lam h0 h1 x₀ v t) hnonstat

/-- Every single-channel (`Fin 1`) distribution along `primitiveSubconscious` is unintegrated, since
it factors trivially as the product of its unique channel marginal. -/
theorem primitiveSubconscious_isUnintegrated_fin_one {P : Type*} [Fintype P]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ (Fin 1 → P)) (v : ℕ → StdSimplex ℝ (Fin 1 → P)) (t : ℕ) :
    IsUnintegrated (primitiveSubconscious lam h0 h1 x₀ v t) := by
  classical
  let x := primitiveSubconscious lam h0 h1 x₀ v t
  refine ⟨fun _ ↦ channelMarginal x 0, ?_⟩
  ext r
  have hr : r = fun _ ↦ r 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  conv_lhs => rw [hr]
  rw [productDist_weights_apply, Fin.prod_univ_one, channelMarginal_weights_apply]
  symm
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ r 0)]
  · simp [x]
  · intro s _ hs
    have hs0 : s 0 ≠ r 0 := fun h ↦ hs (funext fun i ↦ by rw [Fin.eq_zero i, h])
    simp [hs0]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-! ### 2. Single-channel feedback and boundary counterexamples at void -/

/-- When `x` assigns positive probability to `voidPat`, no distribution `y` can simultaneously
preserve the pair probability on `{voidPat, voidPat}` and annihilate `{voidPat}` in the fresh
branch `voidPat ≠ p`. -/
theorem no_channelFeedback_at_void_of_ne {P : Type*} [DecidableEq P]
    (voidPat : P) (x : StdSimplex ℝ P) (hx : 0 < x.weights voidPat) :
    ¬ ∃ y : StdSimplex ℝ P,
      subsetProb y {voidPat, voidPat} = subsetProb x {voidPat, voidPat} ∧
        subsetProb y {voidPat} = 0 := by
  rintro ⟨y, hpair, hzero⟩
  have hset : ({voidPat, voidPat} : Finset P) = {voidPat} := by ext; simp
  rw [hset, subsetProb_singleton, subsetProb_singleton] at hpair
  rw [subsetProb_singleton] at hzero
  linarith

/-- When `x` assigns positive probability to `voidPat` and `β < 1`, no distribution `y` can
simultaneously preserve the pair probability on `{voidPat, voidPat}` and scale `{voidPat}` by `β`
in the repeated branch `voidPat = p`. -/
theorem no_channelFeedback_at_void_of_eq {P : Type*} [DecidableEq P]
    (voidPat : P) {β : ℝ} (hβ : β < 1) (x : StdSimplex ℝ P) (hx : 0 < x.weights voidPat) :
    ¬ ∃ y : StdSimplex ℝ P,
      subsetProb y {voidPat, voidPat} = subsetProb x {voidPat, voidPat} ∧
        subsetProb y {voidPat} = β * subsetProb x {voidPat} := by
  rintro ⟨y, hpair, hdecay⟩
  have hset : ({voidPat, voidPat} : Finset P) = {voidPat} := by ext; simp
  rw [hset, subsetProb_singleton, subsetProb_singleton] at hpair
  rw [subsetProb_singleton, subsetProb_singleton] at hdecay
  nlinarith

/-- For every previous pattern `p : P` and every decay factor `β < 1`, the literal single-channel
feedback equations have no solution at current pattern `q = voidPat` whenever
`0 < x.weights voidPat`. -/
theorem no_literal_channelFeedback_at_void {P : Type*} [DecidableEq P]
    (voidPat : P) {β : ℝ} (hβ : β < 1) (x : StdSimplex ℝ P) (p : P)
    (hx : 0 < x.weights voidPat) :
    ¬ ∃ y : StdSimplex ℝ P,
      subsetProb y {voidPat, voidPat} = subsetProb x {voidPat, voidPat} ∧
        (voidPat ≠ p → subsetProb y {voidPat} = 0) ∧
        (voidPat = p → subsetProb y {voidPat} = β * subsetProb x {voidPat}) := by
  rintro ⟨y, hpair, hne, heq⟩
  rcases eq_or_ne voidPat p with h | h
  · exact no_channelFeedback_at_void_of_eq voidPat hβ x hx ⟨y, hpair, heq h⟩
  · exact no_channelFeedback_at_void_of_ne voidPat x hx ⟨y, hpair, hne h⟩

/-- Concrete instantiation of the `q = void` inconsistency on `ExamplePattern` with initial
point-mass distribution `{void ↦ 1}`, current pattern `void`, and previous pattern `house`. -/
theorem no_channelFeedback_example_void_house {β : ℝ} (hβ : β < 1) :
    ExamplePattern.void ≠ ExamplePattern.house ∧
      ¬ ∃ y : StdSimplex ℝ ExamplePattern,
        subsetProb y {.void, .void} =
            subsetProb (StdSimplex.single (R := ℝ) ExamplePattern.void) {.void, .void} ∧
          (ExamplePattern.void ≠ ExamplePattern.house → subsetProb y {.void} = 0) ∧
          (ExamplePattern.void = ExamplePattern.house →
            subsetProb y {.void} =
              β * subsetProb (StdSimplex.single (R := ℝ) ExamplePattern.void) {.void}) := by
  refine ⟨by decide, no_literal_channelFeedback_at_void ExamplePattern.void hβ
    (StdSimplex.single ExamplePattern.void) ExamplePattern.house ?_⟩
  simp

private lemma sum_eq_of_pair_sum_eq {P : Type*} [Fintype P]
    {f g : P → ℝ} {u v : P} (huv : u ≠ v)
    (hpair : f u + f v = g u + g v)
    (hrest : ∀ r, r ≠ u → r ≠ v → f r = g r) :
    ∑ r : P, f r = ∑ r : P, g r := by
  classical
  have hsub : ({u, v} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub,
    Finset.sum_pair huv, Finset.sum_pair huv, hpair]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  exact hrest r hr.2.1 hr.2.2

/-- Single-channel C2S feedback update $\mathit{cs}_\beta(x, p, q)$ for void pattern `voidPat`,
decay factor `β ∈ [0, 1]`, previous pattern `p`, and current pattern `q`. When `q = voidPat`,
returns `x`; when `q ≠ voidPat` and `q ≠ p`, transfers all probability from `voidPat` to `q`;
when `q ≠ voidPat` and `q = p`, decays `q` by `β` and transfers `(1 - β) x(q)` to `voidPat`. -/
noncomputable def channelFeedback {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) (p q : P) : StdSimplex ℝ P := by
  classical
  exact
    if hqv : q = voidPat then
      x
    else if q = p then
      mkSimplex
        (fun r ↦
          if r = voidPat then x.weights voidPat + (1 - β) * x.weights q
          else if r = q then β * x.weights q
          else x.weights r)
        (fun r ↦ by
          split_ifs
          · exact add_nonneg (x.weights_nonneg voidPat)
              (mul_nonneg (sub_nonneg.mpr hβ1) (x.weights_nonneg q))
          · exact mul_nonneg hβ0 (x.weights_nonneg q)
          · exact x.weights_nonneg r)
        (by
          rw [sum_eq_of_pair_sum_eq (g := x.weights) (Ne.symm hqv)
            (by simp [hqv]; ring) (fun r hrv hrq ↦ by simp [hrv, hrq])]
          exact x.total_of_fintype)
    else
      mkSimplex
        (fun r ↦
          if r = voidPat then 0
          else if r = q then x.weights voidPat + x.weights q
          else x.weights r)
        (fun r ↦ by
          split_ifs
          · exact le_rfl
          · exact add_nonneg (x.weights_nonneg voidPat) (x.weights_nonneg q)
          · exact x.weights_nonneg r)
        (by
          rw [sum_eq_of_pair_sum_eq (g := x.weights) (Ne.symm hqv)
            (by simp [hqv]) (fun r hrv hrq ↦ by simp [hrv, hrq])]
          exact x.total_of_fintype)

@[simp, grind =]
theorem channelFeedback_of_eq_void {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) (p : P) :
    channelFeedback voidPat β hβ0 hβ1 x p voidPat = x := by
  classical
  simp [channelFeedback]

/-- When the current pattern `q` equals `voidPat`, `channelFeedback` leaves `x` unchanged. -/
theorem channelFeedback_eq_of_eq_void {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q = voidPat) :
    channelFeedback voidPat β hβ0 hβ1 x p q = x := by
  rw [hqv, channelFeedback_of_eq_void]

/-- `channelFeedback` leaves the weight of every pattern `r ∉ {voidPat, q}` unchanged. -/
theorem channelFeedback_weights_of_ne {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q r : P} (hrv : r ≠ voidPat) (hrq : r ≠ q) :
    (channelFeedback voidPat β hβ0 hβ1 x p q).weights r = x.weights r := by
  classical
  dsimp [channelFeedback]
  split_ifs <;> simp [hrv, hrq]

/-- Weight of `voidPat` after fresh-pattern feedback (`q ≠ voidPat`, `q ≠ p`). -/
theorem channelFeedback_weights_void_of_ne {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q ≠ p) :
    (channelFeedback voidPat β hβ0 hβ1 x p q).weights voidPat = 0 := by
  classical
  simp [channelFeedback, hqv, hqp]

/-- Weight of `q` after fresh-pattern feedback (`q ≠ voidPat`, `q ≠ p`). -/
theorem channelFeedback_weights_current_of_ne {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q ≠ p) :
    (channelFeedback voidPat β hβ0 hβ1 x p q).weights q =
      x.weights voidPat + x.weights q := by
  classical
  simp [channelFeedback, hqv, hqp]

/-- Weight of `voidPat` after repeated-pattern feedback (`q ≠ voidPat`, `q = p`). -/
theorem channelFeedback_weights_void_of_eq {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q = p) :
    (channelFeedback voidPat β hβ0 hβ1 x p q).weights voidPat =
      x.weights voidPat + (1 - β) * x.weights q := by
  classical
  cases hqp
  simp [channelFeedback, hqv]

/-- Weight of `q` after repeated-pattern feedback (`q ≠ voidPat`, `q = p`). -/
theorem channelFeedback_weights_current_of_eq {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q = p) :
    (channelFeedback voidPat β hβ0 hβ1 x p q).weights q = β * x.weights q := by
  classical
  cases hqp
  simp [channelFeedback, hqv]

/-- `channelFeedback` preserves the combined probability mass of `{voidPat, q}` for all `p` and
`q`. -/
theorem subsetProb_channelFeedback_void_pair {P : Type*} [Fintype P] [DecidableEq P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) (p q : P) :
    subsetProb (channelFeedback voidPat β hβ0 hβ1 x p q) {voidPat, q} =
      subsetProb x {voidPat, q} := by
  rcases eq_or_ne q voidPat with hqv | hqv
  · rw [hqv, channelFeedback_of_eq_void]
  · rw [subsetProb_def, subsetProb_def, Finset.sum_pair (Ne.symm hqv),
      Finset.sum_pair (Ne.symm hqv)]
    rcases eq_or_ne q p with hqp | hqp
    · rw [channelFeedback_weights_void_of_eq voidPat β hβ0 hβ1 x hqv hqp,
        channelFeedback_weights_current_of_eq voidPat β hβ0 hβ1 x hqv hqp]
      ring
    · rw [channelFeedback_weights_void_of_ne voidPat β hβ0 hβ1 x hqv hqp,
        channelFeedback_weights_current_of_ne voidPat β hβ0 hβ1 x hqv hqp]
      ring

/-- When the current pattern `q` is non-void and fresh (`q ≠ p`), `channelFeedback` sets the
probability of `{voidPat}` to `0`. -/
theorem subsetProb_channelFeedback_void_of_ne {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q ≠ p) :
    subsetProb (channelFeedback voidPat β hβ0 hβ1 x p q) {voidPat} = 0 := by
  rw [subsetProb_singleton, channelFeedback_weights_void_of_ne voidPat β hβ0 hβ1 x hqv hqp]

/-- When the current pattern `q` is non-void and equals the previous pattern `p`,
`channelFeedback` scales the probability of `{q}` by `β`. -/
theorem subsetProb_channelFeedback_current_of_eq {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) (hqp : q = p) :
    subsetProb (channelFeedback voidPat β hβ0 hβ1 x p q) {q} = β * subsetProb x {q} := by
  rw [subsetProb_singleton, subsetProb_singleton,
    channelFeedback_weights_current_of_eq voidPat β hβ0 hβ1 x hqv hqp]

/-- For every non-void current pattern `q ≠ voidPat`, `channelFeedback voidPat β hβ0 hβ1 x p q`
is the unique distribution preserving `{voidPat, q}` mass, leaving all coordinates outside
`{voidPat, q}` fixed, and satisfying the fresh/decay boundary equation. -/
theorem channelFeedback_unique {P : Type*} [Fintype P] [DecidableEq P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x y : StdSimplex ℝ P) {p q : P} (hqv : q ≠ voidPat) :
    y = channelFeedback voidPat β hβ0 hβ1 x p q ↔
      subsetProb y {voidPat, q} = subsetProb x {voidPat, q} ∧
        (q ≠ p → subsetProb y {voidPat} = 0) ∧
        (q = p → subsetProb y {q} = β * subsetProb x {q}) ∧
        ∀ r, r ≠ voidPat → r ≠ q → y.weights r = x.weights r := by
  constructor
  · rintro rfl
    exact ⟨subsetProb_channelFeedback_void_pair voidPat β hβ0 hβ1 x p q,
      subsetProb_channelFeedback_void_of_ne voidPat β hβ0 hβ1 x hqv,
      subsetProb_channelFeedback_current_of_eq voidPat β hβ0 hβ1 x hqv,
      fun _ hrv hrq ↦ channelFeedback_weights_of_ne voidPat β hβ0 hβ1 x hrv hrq⟩
  · rintro ⟨hpair, hfresh, hdecay, hrest⟩
    rw [subsetProb_def, subsetProb_def, Finset.sum_pair (Ne.symm hqv),
      Finset.sum_pair (Ne.symm hqv)] at hpair
    ext r
    rcases eq_or_ne r voidPat with hrv | hrv
    · rw [hrv]
      rcases eq_or_ne q p with hqp | hqp
      · have hq := hdecay hqp
        rw [subsetProb_singleton, subsetProb_singleton] at hq
        rw [channelFeedback_weights_void_of_eq voidPat β hβ0 hβ1 x hqv hqp]
        linarith
      · have hv := hfresh hqp
        rw [subsetProb_singleton] at hv
        rw [channelFeedback_weights_void_of_ne voidPat β hβ0 hβ1 x hqv hqp, hv]
    · rcases eq_or_ne r q with hrq | hrq
      · rw [hrq]
        rcases eq_or_ne q p with hqp | hqp
        · have hq := hdecay hqp
          rw [subsetProb_singleton, subsetProb_singleton] at hq
          rw [channelFeedback_weights_current_of_eq voidPat β hβ0 hβ1 x hqv hqp, hq]
        · have hv := hfresh hqp
          rw [subsetProb_singleton] at hv
          rw [channelFeedback_weights_current_of_ne voidPat β hβ0 hβ1 x hqv hqp]
          linarith
      · rw [hrest r hrv hrq, channelFeedback_weights_of_ne voidPat β hβ0 hβ1 x hrv hrq]

/-! ### 3. Multi-channel C2S feedback and product factorization -/

/-- `productDist` is injective: the single-channel factors of an unintegrated product distribution
are uniquely recovered as its channel marginals. -/
theorem productDist_injective {n : ℕ} {P : Type*} [Fintype P] :
    Function.Injective (productDist (n := n) (P := P)) := by
  intro f g hfg
  funext i
  rw [← channelMarginal_productDist f i, ← channelMarginal_productDist g i, hfg]

/-- An $n$-channel distribution is unintegrated if and only if it equals the product of its
single-channel marginals. -/
theorem isUnintegrated_iff_eq_productDist_channelMarginal {n : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) :
    IsUnintegrated x ↔ x = productDist (channelMarginal x) := by
  rw [isUnintegrated_iff]
  constructor
  · rintro ⟨f, rfl⟩
    congr 1
    funext i
    exact (channelMarginal_productDist f i).symm
  · intro hx
    exact ⟨channelMarginal x, hx⟩

/-- Multi-channel C2S feedback update
$\mathit{CS}_\beta(x, r, s) = \prod_{i=1}^n \mathit{cs}_\beta(x_i, r_i, s_i)$ computed from the
single-channel marginals `x_i = channelMarginal x i`. -/
noncomputable def c2sFeedback {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ (Fin n → P)) (r s : Fin n → P) : StdSimplex ℝ (Fin n → P) :=
  productDist (fun i ↦ channelFeedback voidPat β hβ0 hβ1 (channelMarginal x i) (r i) (s i))

/-- Defining formula for `c2sFeedback`. -/
theorem c2sFeedback_def {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ (Fin n → P)) (r s : Fin n → P) :
    c2sFeedback voidPat β hβ0 hβ1 x r s =
      productDist (fun i ↦
        channelFeedback voidPat β hβ0 hβ1 (channelMarginal x i) (r i) (s i)) := by
  rfl

@[simp, grind =]
theorem c2sFeedback_productDist {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f : Fin n → StdSimplex ℝ P) (r s : Fin n → P) :
    c2sFeedback voidPat β hβ0 hβ1 (productDist f) r s =
      productDist (fun i ↦ channelFeedback voidPat β hβ0 hβ1 (f i) (r i) (s i)) := by
  simp [c2sFeedback]

/-- Every output of `c2sFeedback` is an unintegrated product distribution. -/
@[simp]
theorem isUnintegrated_c2sFeedback {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ (Fin n → P)) (r s : Fin n → P) :
    IsUnintegrated (c2sFeedback voidPat β hβ0 hβ1 x r s) :=
  isUnintegrated_productDist _

@[simp, grind =]
theorem channelMarginal_c2sFeedback {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : StdSimplex ℝ (Fin n → P)) (r s : Fin n → P) (i : Fin n) :
    channelMarginal (c2sFeedback voidPat β hβ0 hβ1 x r s) i =
      channelFeedback voidPat β hβ0 hβ1 (channelMarginal x i) (r i) (s i) := by
  simp [c2sFeedback]

/-! ### 4. Marginal reconciliation for convex subconscious mixtures -/

/-- Channel marginalization commutes with convex tracking `trackDist`. -/
@[simp, grind =]
theorem channelMarginal_trackDist {n : ℕ} {P : Type*}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v x : StdSimplex ℝ (Fin n → P)) (i : Fin n) :
    channelMarginal (trackDist lam h0 h1 v x) i =
      trackDist lam h0 h1 (channelMarginal v i) (channelMarginal x i) := by
  apply StdSimplex.weights_inj.mp
  rw [channelMarginal_def, trackDist_def, trackDist_def, StdSimplex.weights_map,
    StdSimplex.weights_convexCombPair, StdSimplex.weights_convexCombPair,
    channelMarginal_def, channelMarginal_def, StdSimplex.weights_map, StdSimplex.weights_map,
    Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

/-- Each channel marginal of `primitiveSubconscious` evolves independently via single-channel
`primitiveSubconscious` driven by the corresponding marginal of the external stream. -/
theorem channelMarginal_primitiveSubconscious {n : ℕ} {P : Type*}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (v : ℕ → StdSimplex ℝ (Fin n → P))
    (i : Fin n) (t : ℕ) :
    channelMarginal (primitiveSubconscious lam h0 h1 x₀ v t) i =
      primitiveSubconscious lam h0 h1 (channelMarginal x₀ i)
        (fun k ↦ channelMarginal (v k) i) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Applying `c2sFeedback` to a convex mixture `trackDist lam h0 h1 v x` equals the product of
single-channel `channelFeedback` applied to the convexly tracked marginals of `v` and `x`. -/
theorem c2sFeedback_trackDist {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v x : StdSimplex ℝ (Fin n → P)) (r s : Fin n → P) :
    c2sFeedback voidPat β hβ0 hβ1 (trackDist lam h0 h1 v x) r s =
      productDist (fun i ↦
        channelFeedback voidPat β hβ0 hβ1
          (trackDist lam h0 h1 (channelMarginal v i) (channelMarginal x i)) (r i) (s i)) := by
  simp [c2sFeedback]

/-- Marginal reconciliation for unintegrated products: applying `c2sFeedback` to the joint convex
mixture `trackDist lam h0 h1 (productDist f) (productDist g)` equals the product of channelwise
`channelFeedback` applied to `trackDist lam h0 h1 (f i) (g i)`. -/
theorem c2sFeedback_trackDist_productDist {n : ℕ} {P : Type*} [Fintype P]
    (voidPat : P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f g : Fin n → StdSimplex ℝ P) (r s : Fin n → P) :
    c2sFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 (productDist f) (productDist g)) r s =
      productDist (fun i ↦
        channelFeedback voidPat β hβ0 hβ1 (trackDist lam h0 h1 (f i) (g i)) (r i) (s i)) := by
  simp [c2sFeedback]

/-- Equal-weight convex tracking `trackDist (1 / 2)` of two unintegrated two-channel product
distributions (`(house, house)` and `(face, face)`) on `Fin 2 → ExamplePattern` is not
unintegrated. -/
theorem not_isUnintegrated_trackDist_example :
    ¬ IsUnintegrated
      (trackDist (1 / 2) (by norm_num) (by norm_num)
        (productDist (fun _ : Fin 2 ↦ StdSimplex.single (R := ℝ) ExamplePattern.house))
        (productDist (fun _ : Fin 2 ↦ StdSimplex.single (R := ℝ) ExamplePattern.face))) := by
  rw [isUnintegrated_iff_eq_productDist_channelMarginal]
  intro heq
  have hval := congr_arg (fun d ↦ d.weights (fun _ : Fin 2 ↦ ExamplePattern.house)) heq
  simp only [trackDist_weights_apply, productDist_weights_apply, channelMarginal_trackDist,
    channelMarginal_productDist, Fin.prod_univ_two, StdSimplex.weights_single] at hval
  have hhv : ExamplePattern.house ≠ ExamplePattern.face := by decide
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hhv] at hval
  norm_num at hval

end Papers.arxiv_2510_06297
