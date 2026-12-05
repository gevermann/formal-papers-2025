module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09455.NeuronMerging

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Boundary Conditions in Literal Corollary 1

This module proves concrete, intended-domain ReLU DNN counterexamples demonstrating why the two
refinements formalized in `Papers.arxiv_2506_09455.NeuronMerging`
(`cor_abstraction_correctness_fresh` and `cor_abstraction_correctness_accum`) are necessary for
step-by-step inclusion `f̂(x) ⊆ f̂'(x)` and `unsat` transfer in Corollary 1
(`lem:abstraction-correctnes-conditions`, `main.tex:462–476`) of `arXiv:2506.09455`.

## Main results

* `Papers.arxiv_2506_09455.counterexample_cor1_repeated_merge_overwrite`: applying literal
  Proposition 1 (`mergeAt`) to the same hidden layer `k = 1` twice (permitted by literal `k' ≤ k`)
  overwrites `Î₂` and breaks both `g(x) ⊆ g'(x)` and `unsat(g') → unsat(g)`.
* `Papers.arxiv_2506_09455.counterexample_cor1_exact_vs_abstract_bound`: even under strictly
  sequential merging (`k' = 1 < k = 2`, fresh error `{0}` at layer 3), using a bound `I₂` valid
  only for the original network's exact hidden set `ℋ*_2` (rather than the abstract hidden set
  `ℋ̂_2(P)`) breaks both `g₁(x) ⊆ g₂(x)` and `unsat(g₂) → unsat(g₁)`.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix

/-- Helper: `orderEmbOfFin` on a singleton finset returns its sole element. -/
private theorem orderEmbOfFin_of_singleton {n : ℕ} {S : Finset (Fin n)} {a : Fin n}
    (hS : S = {a}) (h0 : 0 < S.card) : S.orderEmbOfFin rfl ⟨0, h0⟩ = a := by
  have hmem : S.orderEmbOfFin rfl ⟨0, h0⟩ ∈ ({a} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨0, h0⟩
  exact Finset.mem_singleton.mp hmem

/-- Helper: `orderEmbOfFin` on a 2-element finset `{a, b}` (`a < b`) returns `a` then `b`. -/
private theorem orderEmbOfFin_of_pair {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (hS : S = {a, b}) (hab : a < b) (h0 : 0 < S.card) (h1 : 1 < S.card) :
    S.orderEmbOfFin rfl ⟨0, h0⟩ = a ∧ S.orderEmbOfFin rfl ⟨1, h1⟩ = b := by
  have hm0 : S.orderEmbOfFin rfl ⟨0, h0⟩ ∈ ({a, b} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨0, h0⟩
  have hm1 : S.orderEmbOfFin rfl ⟨1, h1⟩ ∈ ({a, b} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨1, h1⟩
  have hlt : S.orderEmbOfFin rfl ⟨0, h0⟩ < S.orderEmbOfFin rfl ⟨1, h1⟩ :=
    (S.orderEmbOfFin rfl).strictMono (by change (0 : ℕ) < 1; omega)
  rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0a | h0b <;> rcases hm1 with h1a | h1b
  · rw [h0a, h1a] at hlt; exact absurd hlt (lt_irrefl a)
  · exact ⟨h0a, h1b⟩
  · rw [h0b, h1a] at hlt; exact absurd (lt_trans hab hlt) (lt_irrefl a)
  · rw [h0b, h1b] at hlt; exact absurd hlt (lt_irrefl b)

/-- Helper: sum over a 1-element `Fin k` type. -/
private theorem sum_fin_of_card_one {k : ℕ} (hk : k = 1) (f : Fin k → ℝ) :
    ∑ j : Fin k, f j = f ⟨0, by omega⟩ := by
  subst hk
  exact Finset.sum_singleton f 0

/-- Helper: sum over a 2-element `Fin k` type. -/
private theorem sum_fin_of_card_two {k : ℕ} (hk : k = 2) (f : Fin k → ℝ) :
    ∑ j : Fin k, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hk
  exact Fin.sum_univ_two f

/-- Concrete 2-layer ReLU DNN with 3 hidden neurons used to show why repeated merging of the same
layer (`k' ≤ k`) cannot overwrite `Î_{k+1}`. -/
private def ceRepeatDNN : DNN 2 1 1 :=
  let l₁ : Layer 1 3 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let l₂ : Layer 3 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then (10 : ℝ) else if j = 1 then 1 else 0,
    0, relu⟩
  .cons l₁ (.cons l₂ .nil)

/-- Non-degenerate input hyperrectangle `[1, 2] ⊆ ℝ¹` for the Corollary 1 counterexamples. -/
private def ceBox12 : Box 1 where
  lower _ := 1
  upper _ := 2
  lower_le _ := by norm_num

/-- Helper: concrete 2-layer `mergeAt 0` reduction. -/
private theorem mergeAt_two_zero {n₀ n₁ n₂ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (AbstractDNN.cons l₁ (.cons l₂ .nil)).mergeAt 0 B I =
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecond l₂ B I) .nil) := by rfl

/-- Helper: concrete 3-layer `mergeAt 0` reduction. -/
private theorem mergeAt_three_zero {n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (l₃ : AbstractLayer n₂ n₃)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (AbstractDNN.cons l₁ (.cons l₂ (.cons l₃ .nil))).mergeAt 0 B I =
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecond l₂ B I) (.cons l₃ .nil)) := by rfl

/-- Helper: concrete 3-layer `mergeAt 1` reduction. -/
private theorem mergeAt_three_one {n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (l₃ : AbstractLayer n₂ n₃)
    (B : Finset (Fin n₂)) (I : Set (Fin n₂ → ℝ)) :
    (AbstractDNN.cons l₁ (.cons l₂ (.cons l₃ .nil))).mergeAt 1 B I =
      .cons l₁ (.cons (mergeLayerFirst l₂ B) (.cons (mergeLayerSecond l₃ B I) .nil)) := by rfl

/-- Helper for Counterexample 1: `11 ∈ g.eval (fun _ ↦ 1)` after merging neuron `0` with weight
`10` and bound `[1, 2]`. -/
private theorem ceRepeat_eleven_mem :
    let B₁ : Finset (Fin 3) := {0}
    let I₁ : Box 3 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
    let g := ceRepeatDNN.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin 3 → ℝ))
    (fun _ : Fin 1 ↦ (11 : ℝ)) ∈ g.eval (fun _ ↦ 1) := by
  intro B₁ I₁ g
  have hg : g = .cons (mergeLayerFirst (Layer.mk (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 relu).toAbstract
      B₁) (.cons (mergeLayerSecond (Layer.mk (Matrix.of fun _ j ↦ if j = 0 then (10 : ℝ)
        else if j = 1 then 1 else 0) 0 relu).toAbstract B₁ (I₁ : Set (Fin 3 → ℝ))) .nil) :=
    mergeAt_two_zero _ _ B₁ (I₁ : Set (Fin 3 → ℝ))
  rw [hg, AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil,
    AbstractLayer.mem_evalSet_iff]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ 10, ?_, ?_⟩
  · rw [AbstractLayer.mem_evalSet_iff]
    refine ⟨fun _ ↦ 1, rfl, 0, ?_, ?_⟩
    · rw [mergeLayerFirst_errBound]
      exact ⟨0, by rw [Layer.toAbstract_errBound]; rfl, by simp⟩
    · funext i
      simp [applyAct_apply, relu_eq, restrictRows_apply, mulVec, dotProduct]
  · rw [mergeLayerSecond_errBound]
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩,
      by funext i; exact restrictVec_apply _ _ _⟩, ?_⟩
    funext i
    simp only [mulVec, dotProduct, restrictCols_apply, Layer.toAbstract_weight, Matrix.of_apply,
      mul_one]
    rw [sum_fin_of_card_one (by decide : B₁.card = 1)]
    have h0emb : (B₁.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 3) = 0 :=
      orderEmbOfFin_of_singleton rfl _
    rw [h0emb]
    norm_num
  · funext i
    simp only [applyAct_apply, relu_eq, mergeLayerSecond_act, mergeLayerSecond_weight,
      mergeLayerSecond_bias, Layer.toAbstract_act, Layer.toAbstract_weight, Layer.toAbstract_bias,
      mulVec, dotProduct, restrictCols_apply, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      mul_one]
    rw [sum_fin_of_card_two (by decide : B₁ᶜ.card = 2)]
    have hpair := orderEmbOfFin_of_pair (by decide : B₁ᶜ = {1, 2}) (by decide : (1 : Fin 3) < 2)
      (by decide) (by decide)
    rw [hpair.1, hpair.2]
    norm_num

/-- **Counterexample 1 to Literal Corollary 1 (`lem:abstraction-correctnes-conditions`,
`main.tex:462–476`)**:
on a genuine 2-layer ReLU DNN and non-degenerate hyperrectangle `P = [1, 2]`, applying literal
Proposition 1 (`mergeAt`) to layer `k = 1` a *second* time (permitted by literal `k' ≤ k`)
overwrites `Î₂` from the first merge and breaks both `g(x) ⊆ g'(x)` and `unsat(g') → unsat(g)`,
even when every bound `I₁` is the exact hidden reachable box. -/
theorem counterexample_cor1_repeated_merge_overwrite :
    ∃ (f : DNN 2 1 1) (P : Box 1) (Q : Set (Fin 1 → ℝ))
      (B₁ : Finset (Fin (f.toAbstract.width 1)))
      (I₁ : Box (f.toAbstract.width 1)),
      f.AllMonotone ∧
      (∀ v ∈ f.toAbstract.evalHiddenSet (P : Set _) 1, v ∈ I₁) ∧
      let g := f.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin (f.toAbstract.width 1) → ℝ))
      ∃ (B₂ : Finset (Fin (g.width 1))) (I₂ : Box (g.width 1)),
        (∀ v ∈ g.evalHiddenSet (P : Set _) 1, v ∈ I₂) ∧
        let g' := g.mergeAt 0 B₂ (I₂ : Set (Fin (g.width 1) → ℝ))
        (∃ x ∈ P, ¬ (g.eval x ⊆ g'.eval x)) ∧
        g'.Unsat (P : Set _) Q ∧ ¬ g.Unsat (P : Set _) Q := by
  let P := ceBox12
  let Q : Set (Fin 1 → ℝ) := {y | 10 ≤ y 0}
  let B₁ : Finset (Fin 3) := {0}
  let I₁ : Box 3 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  refine ⟨ceRepeatDNN, P, Q, B₁, I₁, ⟨relu_monotone, relu_monotone, trivial⟩, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
        relu).toAbstract.evalSet (P : Set (Fin 1 → ℝ)) := by
      have heq := AbstractDNN.evalHiddenSet_cons_firstHidden
        (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract
        (Layer.mk (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 0 then (10 : ℝ)
          else if j = 1 then 1 else 0) 0 relu).toAbstract .nil (P : Set (Fin 1 → ℝ)) (by decide)
      exact heq ▸ hv
    rcases (AbstractLayer.mem_evalSet_iff _ _ v).mp hv' with ⟨x, hx, e, he, rfl⟩
    have he0 : e = 0 := by
      rw [Layer.toAbstract_errBound] at he
      exact he
    subst he0
    have hxlo : 1 ≤ x 0 := hx.1 0
    have hxhi : x 0 ≤ 2 := hx.2 0
    have hval : ∀ j : Fin 3,
        applyAct (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.act
          ((Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.weight *ᵥ
            x + (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.bias
            + 0) j = max 0 (x 0) := by
      intro j
      simp [applyAct_apply, relu_eq, mulVec, dotProduct]
    exact ⟨fun i ↦ (le_trans hxlo (le_max_right _ _)).trans_eq (hval i).symm,
      fun i ↦ (hval i).trans_le (max_le (by norm_num) hxhi)⟩
  · let g := ceRepeatDNN.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin 3 → ℝ))
    let B₂ : Finset (Fin B₁ᶜ.card) := {⟨1, by decide⟩}
    let I₂ : Box B₁ᶜ.card := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
    have hupper : ∀ x ∈ P, ∀ y ∈ (g.mergeAt 0 B₂ (I₂ : Set (Fin B₁ᶜ.card → ℝ))).eval x,
        y 0 ≤ 2 := by
      intro x hx y hy
      have hg' : g.mergeAt 0 B₂ (I₂ : Set (Fin B₁ᶜ.card → ℝ)) =
          .cons (mergeLayerFirst (mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦
            (1 : ℝ)) 0 relu).toAbstract B₁) B₂)
          (.cons (mergeLayerSecond (mergeLayerSecond (Layer.mk (Matrix.of fun (_ : Fin 1)
            (j : Fin 3) ↦ if j = 0 then (10 : ℝ) else if j = 1 then 1 else 0) 0 relu).toAbstract B₁
            (I₁ : Set (Fin 3 → ℝ))) B₂ (I₂ : Set (Fin B₁ᶜ.card → ℝ))) .nil) :=
        mergeAt_two_zero _ _ B₂ (I₂ : Set (Fin B₁ᶜ.card → ℝ))
      rw [hg', AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil,
        AbstractLayer.mem_evalSet_iff] at hy
      rcases hy with ⟨h₁, hh₁, e₂, he₂, rfl⟩
      rcases (AbstractLayer.mem_evalSet_iff _ _ h₁).mp hh₁ with ⟨x', hx', e₁, he₁, rfl⟩
      rw [Set.mem_singleton_iff] at hx'
      subst x'
      rw [mergeLayerFirst_errBound, Set.mem_image] at he₁
      rcases he₁ with ⟨_, he₁', rfl⟩
      rw [mergeLayerFirst_errBound, Set.mem_image] at he₁'
      rcases he₁' with ⟨_, he₀, rfl⟩
      simp only [Layer.toAbstract_errBound, Set.mem_singleton_iff] at he₀
      subst he₀
      rw [mergeLayerSecond_errBound] at he₂
      rcases he₂ with ⟨v, _, rfl⟩
      have hxlo : 1 ≤ x 0 := hx.1 0
      have hxhi : x 0 ≤ 2 := hx.2 0
      have hpair1 := orderEmbOfFin_of_pair (by decide : B₁ᶜ = {1, 2}) (by decide : (1 : Fin 3) < 2)
        (by decide) (by decide)
      have hB2 : B₂.orderEmbOfFin rfl ⟨0, by decide⟩ = ⟨1, by decide⟩ :=
        orderEmbOfFin_of_singleton rfl _
      have hB2c : B₂ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
        orderEmbOfFin_of_singleton (by decide : B₂ᶜ = {⟨0, by decide⟩}) _
      have hembB2 : (B₁ᶜ.orderEmbOfFin rfl (B₂.orderEmbOfFin rfl ⟨0, by decide⟩) : Fin 3) = 2 := by
        rw [hB2, hpair1.2]
      have hembBc2 :
          (B₁ᶜ.orderEmbOfFin rfl (B₂ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩) : Fin 3) = 1 := by
        rw [hB2c, hpair1.1]
      simp only [applyAct_apply, relu_eq, mergeLayerSecond_act, mergeLayerSecond_weight,
        mergeLayerSecond_bias, mergeLayerFirst_act, mergeLayerFirst_weight, mergeLayerFirst_bias,
        Layer.toAbstract_act, Layer.toAbstract_weight, Layer.toAbstract_bias, mulVec, dotProduct,
        restrictCols_apply, restrictRows_apply, restrictVec_zero,
        Matrix.of_apply, Pi.add_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_mul, add_zero]
      rw [sum_fin_of_card_one (by decide : B₂ᶜ.card = 1),
        sum_fin_of_card_one (by decide : B₂.card = 1), hembBc2, hembB2]
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, zero_mul, one_mul, add_zero]
      rw [max_eq_right (le_max_left _ _), max_eq_right (by linarith)]
      exact hxhi
    refine ⟨B₂, I₂, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv' : v ∈ (mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
          relu).toAbstract B₁).evalSet (P : Set (Fin 1 → ℝ)) := by
        have heq := AbstractDNN.evalHiddenSet_cons_firstHidden
          (mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
            relu).toAbstract B₁)
          (mergeLayerSecond (Layer.mk (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 0 then
            (10 : ℝ) else if j = 1 then 1 else 0) 0 relu).toAbstract B₁ (I₁ : Set (Fin 3 → ℝ)))
          .nil (P : Set (Fin 1 → ℝ)) (by decide)
        exact heq ▸ hv
      rcases (AbstractLayer.mem_evalSet_iff _ _ v).mp hv' with ⟨x, hx, e, he, rfl⟩
      rw [mergeLayerFirst_errBound] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      rw [Layer.toAbstract_errBound, Set.mem_singleton_iff] at he₀
      subst he₀
      have hxlo : 1 ≤ x 0 := hx.1 0
      have hxhi : x 0 ≤ 2 := hx.2 0
      have hval : ∀ j : Fin B₁ᶜ.card,
          applyAct (mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
              relu).toAbstract B₁).act
            ((mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
              relu).toAbstract B₁).weight *ᵥ x +
              (mergeLayerFirst (Layer.mk (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ)) 0
              relu).toAbstract B₁).bias + restrictVec B₁ᶜ 0) j = max 0 (x 0) := by
        intro j
        simp [applyAct_apply, relu_eq, restrictRows_apply, mulVec, dotProduct]
      exact ⟨fun i ↦ (le_trans hxlo (le_max_right _ _)).trans_eq (hval i).symm,
        fun i ↦ (hval i).trans_le (max_le (by norm_num) hxhi)⟩
    · let x₀ : Fin 1 → ℝ := fun _ ↦ 1
      have hx₀ : x₀ ∈ P := ⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp only [P, ceBox12]; norm_num⟩
      refine ⟨x₀, hx₀, fun hsub ↦ ?_⟩
      have hle : (11 : ℝ) ≤ 2 := hupper x₀ hx₀ _ (hsub ceRepeat_eleven_mem)
      linarith
    · rw [AbstractDNN.unsat_iff]
      intro x hx
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hyQ
      have hle := hupper x hx y hy
      have h10 : (10 : ℝ) ≤ y 0 := hyQ
      linarith
    · intro hunsat
      rw [AbstractDNN.unsat_iff] at hunsat
      let x₀ : Fin 1 → ℝ := fun _ ↦ 1
      have hx₀ : x₀ ∈ P := ⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp only [P, ceBox12]; norm_num⟩
      have h11 : (fun _ : Fin 1 ↦ (11 : ℝ)) ∈ g.eval x₀ ∩ Q :=
        ⟨ceRepeat_eleven_mem, by change (10 : ℝ) ≤ 11; norm_num⟩
      exact (Set.eq_empty_iff_forall_notMem.mp (hunsat x₀ hx₀)) _ h11

/-- Concrete 3-layer ReLU DNN exhibiting the IBP dependency effect: in the original network,
layer 2 neuron `0` cancels `x - x + 2 = 2`, whereas after merging layer 1 neuron `0` with IBP
bound `[1, 2]`, layer 2 neuron `0` reaches `3` at `x = 1`. -/
private def ceExactBoundDNN : DNN 3 1 1 :=
  let l₁ : Layer 1 2 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let l₂ : Layer 2 2 :=
    ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1)
        else (if j = 0 then 0 else 1),
      fun i ↦ if i = 0 then (2 : ℝ) else 0, relu⟩
  let l₃ : Layer 2 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0, 0, relu⟩
  .cons l₁ (.cons l₂ (.cons l₃ .nil))

/-- Helper for Counterexample 2: `3 ∈ g₁.eval (fun _ ↦ 1)` after merging layer 1 neuron `0` with
exact IBP bound `[1, 2]`. -/
private theorem ceExactBound_three_mem :
    let B₁ : Finset (Fin 2) := {0}
    let I₁ : Box 2 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
    let g₁ := ceExactBoundDNN.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin 2 → ℝ))
    (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ g₁.eval (fun _ ↦ 1) := by
  intro B₁ I₁ g₁
  have hg₁ : g₁ = .cons (mergeLayerFirst (Layer.mk (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 relu).toAbstract
      B₁) (.cons (mergeLayerSecond (Layer.mk (Matrix.of fun i j ↦ if i = 0 then
          (if j = 0 then (1 : ℝ) else -1) else (if j = 0 then 0 else 1))
        (fun i ↦ if i = 0 then (2 : ℝ) else 0) relu).toAbstract B₁ (I₁ : Set (Fin 2 → ℝ)))
      (.cons (Layer.mk (Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0) 0 relu).toAbstract
        .nil)) :=
    mergeAt_three_zero _ _ _ B₁ (I₁ : Set (Fin 2 → ℝ))
  rw [hg₁, AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_cons,
    AbstractDNN.evalSet_nil, AbstractLayer.mem_evalSet_iff]
  refine ⟨fun i ↦ if i = 0 then 3 else 1, ?_, 0, by rw [Layer.toAbstract_errBound]; rfl, ?_⟩
  · rw [AbstractLayer.mem_evalSet_iff]
    refine ⟨fun _ ↦ 1, ?_, fun i ↦ if i = 0 then 2 else 0, ?_, ?_⟩
    · rw [AbstractLayer.mem_evalSet_iff]
      refine ⟨fun _ ↦ 1, rfl, 0, ?_, ?_⟩
      · rw [mergeLayerFirst_errBound]
        exact ⟨0, by rw [Layer.toAbstract_errBound]; rfl, by simp⟩
      · funext i
        simp [applyAct_apply, relu_eq, restrictRows_apply, mulVec, dotProduct]
    · rw [mergeLayerSecond_errBound]
      refine ⟨fun _ ↦ 2, ⟨fun _ ↦ 2, ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩,
        by funext i; exact restrictVec_apply _ _ _⟩, ?_⟩
      funext i
      simp only [mulVec, dotProduct, restrictCols_apply, Layer.toAbstract_weight, Matrix.of_apply]
      rw [sum_fin_of_card_one (by decide : B₁.card = 1)]
      have h0emb : (B₁.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 2) = 0 :=
        orderEmbOfFin_of_singleton rfl _
      rw [h0emb]
      fin_cases i <;> norm_num
    · funext i
      simp only [applyAct_apply, relu_eq, mergeLayerSecond_act, mergeLayerSecond_weight,
        mergeLayerSecond_bias, Layer.toAbstract_act, Layer.toAbstract_weight, Layer.toAbstract_bias,
        mulVec, dotProduct, restrictCols_apply, Matrix.of_apply, Pi.add_apply]
      rw [sum_fin_of_card_one (by decide : B₁ᶜ.card = 1)]
      have h1emb : (B₁ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 2) = 1 :=
        orderEmbOfFin_of_singleton (by decide : B₁ᶜ = {1}) _
      rw [h1emb]
      fin_cases i <;> norm_num
  · funext i
    simp [applyAct_apply, relu_eq, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Counterexample 2 to Literal Corollary 1 (`lem:abstraction-correctnes-conditions`,
`main.tex:462–476`)**:
on a genuine 3-layer ReLU DNN and non-degenerate hyperrectangle `P = [1, 2]`, even with strictly
sequential merging (`k' = 1 < k = 2`, so layer 3 has fresh error `{0}`), exact IBP at layer 1,
and the tightest hyperrectangle `I₂ = [2, 2] × [1, 2]` bounding the *original* network's exact
hidden set `ℋ*_2`, merging layer 2 violates `g₁(x) ⊆ g₂(x)` and `unsat(g₂) → unsat(g₁)` because
`I₂` does not bound the *abstract* hidden set `ℋ̂_2(P)` of `g₁`. -/
theorem counterexample_cor1_exact_vs_abstract_bound :
    ∃ (f : DNN 3 1 1) (P : Box 1) (Q : Set (Fin 1 → ℝ))
      (B₁ : Finset (Fin (f.toAbstract.width 1))) (I₁ : Box (f.toAbstract.width 1)),
      f.AllMonotone ∧
      (∀ v ∈ f.toAbstract.evalHiddenSet (P : Set _) 1, v ∈ I₁) ∧
      let g₁ := f.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin (f.toAbstract.width 1) → ℝ))
      ∃ (hw : g₁.width 2 = f.width 2)
        (B₂ : Finset (Fin (g₁.width 2))) (I₂ : Box (g₁.width 2)),
        g₁.layerErrBoundAt (Fin.succ 1) = {0} ∧
        (∀ v ∈ f.exactHiddenSet (P : Set _) 2,
          (fun j ↦ v (Fin.cast hw j)) ∈ I₂) ∧
        let g₂ := g₁.mergeAt 1 B₂ (I₂ : Set (Fin (g₁.width 2) → ℝ))
        (∃ x ∈ P, ¬ (g₁.eval x ⊆ g₂.eval x)) ∧
        g₂.Unsat (P : Set _) Q ∧ ¬ g₁.Unsat (P : Set _) Q := by
  let P := ceBox12
  let Q : Set (Fin 1 → ℝ) := {y | (5 / 2 : ℝ) ≤ y 0}
  let B₁ : Finset (Fin 2) := {0}
  let I₁ : Box 2 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  refine ⟨ceExactBoundDNN, P, Q, B₁, I₁, ⟨relu_monotone, relu_monotone, relu_monotone, trivial⟩,
    ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ (Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0
        relu).toAbstract.evalSet (P : Set (Fin 1 → ℝ)) := by
      have heq := AbstractDNN.evalHiddenSet_cons_firstHidden
        (Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract
        (Layer.mk (Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1)
          else (if j = 0 then 0 else 1)) (fun i ↦ if i = 0 then (2 : ℝ) else 0) relu).toAbstract
        (.cons (Layer.mk (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) 0
          relu).toAbstract .nil) (P : Set (Fin 1 → ℝ)) (by decide)
      exact heq ▸ hv
    rcases (AbstractLayer.mem_evalSet_iff _ _ v).mp hv' with ⟨x, hx, e, he, rfl⟩
    have he0 : e = 0 := by
      rw [Layer.toAbstract_errBound] at he
      exact he
    subst he0
    have hxlo : 1 ≤ x 0 := hx.1 0
    have hxhi : x 0 ≤ 2 := hx.2 0
    have hval : ∀ j : Fin 2,
        applyAct (Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.act
          ((Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.weight *ᵥ
            x + (Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).toAbstract.bias
            + 0) j = max 0 (x 0) := by
      intro j
      simp [applyAct_apply, relu_eq, mulVec, dotProduct]
    exact ⟨fun i ↦ (le_trans hxlo (le_max_right _ _)).trans_eq (hval i).symm,
      fun i ↦ (hval i).trans_le (max_le (by norm_num) hxhi)⟩
  · let g₁ := ceExactBoundDNN.toAbstract.mergeAt 0 B₁ (I₁ : Set (Fin 2 → ℝ))
    let B₂ : Finset (Fin 2) := {0}
    let I₂ : Box 2 :=
      ⟨fun i ↦ if i = 0 then 2 else 1, fun _ ↦ 2, fun i ↦ by fin_cases i <;> norm_num⟩
    have hg₂_eq : ∀ x, ∀ y ∈ (g₁.mergeAt 1 B₂ (I₂ : Set (Fin 2 → ℝ))).eval x, y 0 = 2 := by
      intro x y hy
      have hg₂ : g₁.mergeAt 1 B₂ (I₂ : Set (Fin 2 → ℝ)) =
          .cons (mergeLayerFirst (Layer.mk (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 relu).toAbstract B₁)
          (.cons (mergeLayerFirst (mergeLayerSecond (Layer.mk
            (Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1)
              else (if j = 0 then 0 else 1))
            (fun i ↦ if i = 0 then (2 : ℝ) else 0) relu).toAbstract B₁ (I₁ : Set (Fin 2 → ℝ))) B₂)
          (.cons (mergeLayerSecond (Layer.mk (Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ)
            else 0) 0 relu).toAbstract B₂ (I₂ : Set (Fin 2 → ℝ))) .nil)) :=
        mergeAt_three_one _ _ _ B₂ (I₂ : Set (Fin 2 → ℝ))
      rw [hg₂, AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_cons,
        AbstractDNN.evalSet_nil, AbstractLayer.mem_evalSet_iff] at hy
      rcases hy with ⟨h₂, _, e₃, he₃, rfl⟩
      rw [mergeLayerSecond_errBound] at he₃
      rcases he₃ with ⟨v, ⟨w, hwI₂, rfl⟩, rfl⟩
      have h0B2 : (B₂.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 2) = 0 :=
        orderEmbOfFin_of_singleton rfl _
      have h1B2c : (B₂ᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 2) = 1 :=
        orderEmbOfFin_of_singleton (by decide : B₂ᶜ = {1}) _
      simp only [applyAct_apply, relu_eq, mergeLayerSecond_act, mergeLayerSecond_weight,
        mergeLayerSecond_bias, Layer.toAbstract_act, Layer.toAbstract_weight, Layer.toAbstract_bias,
        mulVec, dotProduct, restrictCols_apply, restrictVec_apply, Matrix.of_apply, Pi.add_apply,
        Pi.zero_apply]
      rw [sum_fin_of_card_one (by decide : B₂ᶜ.card = 1),
        sum_fin_of_card_one (by decide : B₂.card = 1), h1B2c, h0B2]
      have hw0 : w 0 = 2 := le_antisymm (hwI₂.2 0) (hwI₂.1 0)
      rw [hw0]
      norm_num
    refine ⟨rfl, B₂, I₂, ?_, ?_, ?_, ?_, ?_⟩
    · change (AbstractDNN.cons _ (.cons _ (.cons (Layer.mk _ 0 relu).toAbstract
        .nil))).layerErrBoundAt (Fin.succ (Fin.succ 0)) = {0}
      simp only [AbstractDNN.layerErrBoundAt_cons_cons_succ,
        AbstractDNN.layerErrBoundAt_cons_nil_zero, Layer.toAbstract_errBound]
      rfl
    · intro v hv
      rw [DNN.exactHiddenSet_eq_image] at hv
      rcases hv with ⟨x, hx, rfl⟩
      have hxlo : 1 ≤ x 0 := hx.1 0
      have hxhi : x 0 ≤ 2 := hx.2 0
      have h2eq : ∀ j : Fin 2, ceExactBoundDNN.evalLayer x 2 j =
          (Layer.mk (Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1)
            else (if j = 0 then 0 else 1)) (fun i ↦ if i = 0 then (2 : ℝ) else 0) relu).eval
            ((Layer.mk (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 relu).eval x) j := by
        intro j
        change ceExactBoundDNN.evalLayer x (Fin.succ (Fin.succ 0)) j = _
        dsimp only [ceExactBoundDNN]
        rw [DNN.evalLayer_cons_succ, DNN.evalLayer_cons_succ, DNN.evalLayer_cons_zero]
      have hmem : ∀ j : Fin 2, I₂.lower j ≤ ceExactBoundDNN.evalLayer x 2 j ∧
          ceExactBoundDNN.evalLayer x 2 j ≤ I₂.upper j := by
        intro j
        rw [h2eq j]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp only [Layer.eval_apply, relu_eq, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
            Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            one_mul, add_zero, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, I₂]
          rw [max_eq_right (by linarith)]
          norm_num
        · simp only [Layer.eval_apply, relu_eq, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
            Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            one_mul, add_zero, Fin.succ_ne_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            zero_mul, zero_add, I₂]
          rw [max_eq_right (le_max_left _ _)]
          exact ⟨le_trans hxlo (le_max_right _ _), max_le (by norm_num) hxhi⟩
      exact ⟨fun i ↦ (hmem i).1, fun i ↦ (hmem i).2⟩
    · let x₀ : Fin 1 → ℝ := fun _ ↦ 1
      have hx₀ : x₀ ∈ P := ⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp only [P, ceBox12]; norm_num⟩
      refine ⟨x₀, hx₀, fun hsub ↦ ?_⟩
      have h32 : (3 : ℝ) = 2 := hg₂_eq x₀ _ (hsub ceExactBound_three_mem)
      linarith
    · rw [AbstractDNN.unsat_iff]
      intro x _
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hyQ
      have hy2 := hg₂_eq x y hy
      have hy52 : (5 / 2 : ℝ) ≤ y 0 := hyQ
      linarith
    · intro hunsat
      rw [AbstractDNN.unsat_iff] at hunsat
      let x₀ : Fin 1 → ℝ := fun _ ↦ 1
      have hx₀ : x₀ ∈ P := ⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp only [P, ceBox12]; norm_num⟩
      have h3 : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ g₁.eval x₀ ∩ Q :=
        ⟨ceExactBound_three_mem, by change (5 / 2 : ℝ) ≤ 3; norm_num⟩
      exact (Set.eq_empty_iff_forall_notMem.mp (hunsat x₀ hx₀)) _ h3

end Papers.arxiv_2506_09455
